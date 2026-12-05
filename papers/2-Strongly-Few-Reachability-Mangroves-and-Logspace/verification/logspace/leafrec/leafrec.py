"""Leaf-budget recursion (B-ary) for STCON_sf / mangrove reachability.

count(v, K) returns (min(L_v, K), min(N(v,b), k+1) if L_v < K else None), where L_v is the
number of leaves of the unfolding tree T_v (walks from v ending at sinks) and b is the fixed
target.  Raises Reject on a sound certificate of invalidity (depth / node / target caps).

Space model: every level keeps a frame of named registers with fixed bit widths plus the
choice string sigma (a Python str of '0'/'1').  All state that survives a subcall is stored in
the frame object F; transient loop work between subcalls is done only through frame
registers too.  The peak number of bits is computed exactly as max over time of
sum over active frames of (fixed bits + len(sigma)).  Results of count(v,K) are memoised
together with the peak bits of the subcall, which is legal because the computation is
deterministic: a recomputation would use exactly the same space.
"""
import math


class Reject(Exception):
    pass


def bw(x):  # bits to store integers in [0, x]
    return max(1, int(x).bit_length())


class Frame:
    __slots__ = ('v', 'K', 'Kp', 'bottom', 'sigma', 'D', 'cur', 'c', 'acc', 'cb', 'hl', 'nodes',
                 'hd', 'j', 'rcur', 'rd', 'rpos', 'bpos', 'bdep', 'bfield', 'bw', 'field', 'w',
                 'rv', 'rcb')


class Machine:
    def __init__(self, adj, k, target, B):
        self.adj = adj
        self.n = len(adj)
        self.k = k
        self.b = target
        self.B = B
        self.cache = {}
        n = self.n
        self.maxlevel = 0

    # read-only input access ------------------------------------------------
    def nxt(self, w, after):
        """smallest out-neighbour of w larger than `after` (after=-1: first), or None."""
        row = self.adj[w]
        for u in range(after + 1, self.n):
            if row[u]:
                return u
        return None

    def outdeg(self, w):
        return sum(self.adj[w])

    def fixed_bits(self, K):
        n, B, k = self.n, self.B, self.k
        Wn = bw(n)
        # vertices: v cur c rcur ; depth-like: D rd bdep ; hd j field bfield w bw (<= n)
        # sigma positions: rpos bpos (<= B) ; acc rv K Kp (<= K) ; cb rcb (<= k+1) ;
        # hl (<= B) ; nodes (<= nk+1) ; bottom flag
        return (4 * Wn + 3 * Wn + 6 * Wn + 2 * bw(B) + 4 * bw(K) + 2 * bw(k + 1) + bw(B)
                + bw(n * k + 1) + 1)

    # the recursion -----------------------------------------------------------
    def count(self, v, K, level=0):
        key = (v, K)
        if key in self.cache:
            return self.cache[key]
        self.maxlevel = max(self.maxlevel, level)
        F = Frame()
        F.v, F.K = v, K
        F.bottom = K <= self.B
        F.Kp = 1 if F.bottom else -(-K // self.B)
        fixed = self.fixed_bits(K)
        F.sigma = ''
        peak = [fixed]
        cap = (K - 1) if F.bottom else (self.B - 1)
        n, k = self.n, self.k

        def sub(u):
            F.rv, F.rcb, p = self.count(u, F.Kp, level + 1)
            peak[0] = max(peak[0], fixed + len(F.sigma) + p)
            return F.rv, F.rcb

        def inH(u):
            if F.bottom:
                return True
            return sub(u)[0] >= F.Kp

        def hdeg(w):  # uses registers F.c, F.hd
            F.hd = 0
            F.c = self.nxt(w, -1)
            while F.c is not None:
                if inH(F.c):
                    F.hd += 1
                F.c = self.nxt(w, F.c)
            return F.hd

        def hchild(w, idx):  # uses F.c, F.j
            F.j = 0
            F.c = self.nxt(w, -1)
            while True:
                if inH(F.c):
                    if F.j == idx:
                        return F.c
                    F.j += 1
                F.c = self.nxt(w, F.c)

        def replay(D, track):
            """walk from v along sigma for D steps; returns final vertex.  If track, record the
            deepest branching ancestor with spare field in F.bpos/F.bdep/F.bfield/F.bw."""
            F.rcur, F.rd, F.rpos = F.v, 0, 0
            F.bpos = None
            while F.rd < D:
                hdeg(F.rcur)
                if F.hd >= 2:
                    F.w = (F.hd - 1).bit_length()
                    F.field = int(F.sigma[F.rpos:F.rpos + F.w], 2)
                    if track and F.field < F.hd - 1:
                        F.bpos, F.bdep, F.bfield, F.bw = F.rpos, F.rd, F.field, F.w
                    F.rpos += F.w
                    F.rcur = hchild(F.rcur, F.field)
                else:
                    F.rcur = hchild(F.rcur, 0)
                F.rd += 1
            return F.rcur

        def finish(res):
            r = (res[0], res[1], peak[0])
            self.cache[key] = r
            return r

        if not F.bottom:
            sub(v)
            if F.rv < F.Kp:
                return finish((F.rv, F.rcb))
        F.D, F.cur, F.acc, F.cb, F.hl, F.nodes = 0, v, 0, 0, 0, 0
        while True:
            # ---- enter node (walk of length D from v ending at cur)
            F.nodes += 1
            if F.nodes > n * k:
                raise Reject('node cap')
            if F.cur == self.b:
                F.cb += 1
                if F.cb > k:
                    raise Reject('target cap')
            F.hd = 0
            F.c = self.nxt(F.cur, -1)
            while F.c is not None:
                if F.bottom:
                    F.hd += 1
                else:
                    sub(F.c)
                    if F.rv >= F.Kp:
                        F.hd += 1
                    else:
                        F.acc += F.rv
                        F.cb += F.rcb
                        if F.cb > k:
                            raise Reject('target cap')
                        if F.acc >= K:
                            return finish((K, None))
                F.c = self.nxt(F.cur, F.c)
            if self.nxt(F.cur, -1) is None:  # T-leaf
                F.acc += 1
                if F.acc >= K:
                    return finish((K, None))
            if F.hd == 0:
                F.hl += 1
                if not F.bottom and F.hl >= self.B:
                    return finish((K, None))
                replay(F.D, True)
                if F.bpos is None:
                    return finish((F.acc, F.cb))
                F.sigma = F.sigma[:F.bpos] + format(F.bfield + 1, '0%db' % F.bw)
                F.D = F.bdep + 1
                F.cur = replay(F.D, False)
            else:
                if F.D + 1 >= n:
                    raise Reject('depth cap')
                if F.hd >= 2:
                    F.w = (F.hd - 1).bit_length()
                    if len(F.sigma) + F.w > cap:
                        return finish((K, None))
                    F.sigma += '0' * F.w
                F.cur = hchild(F.cur, 0)
                F.D += 1


def default_B(n):
    M = n * n + 2 * bw(n) + 1
    return max(2, math.ceil(math.log2(M)))


def stcon_total(adj, s, t, k=1, B=None):
    """Total decider for STCON_sf: returns (accept, peak_bits, levels)."""
    n = len(adj)
    if k == 0:
        return False, 0, 0
    if B is None:
        B = default_B(n)
    snk = sum(1 for v in range(n) if not any(adj[v]))
    src = sum(1 for v in range(n) if not any(adj[u][v] for u in range(n)))
    if snk == 0 or src == 0:
        return False, 0, 0
    if src < snk:
        adj = [[adj[v][u] for v in range(n)] for u in range(n)]
        s, t = t, s
        snk = src
    K0 = k * snk + 1
    peak, lev = 0, 0
    ans = None
    for b in range(n):
        m = Machine(adj, k, b, B)
        for a in range(n):
            try:
                val, cb, p = m.count(a, K0)
            except Reject:
                return False, max(peak, 0), lev
            peak = max(peak, p)
            lev = max(lev, m.maxlevel + 1)
            if val >= K0:
                return False, peak, lev
            if a == s and b == t:
                ans = cb >= 1
    return ans, peak, lev


def reach_promise(adj, s, t, B=None):
    """Promise version on mangroves: one call count(s, lambda+1).  Returns (answer, peak, levels)."""
    n = len(adj)
    if B is None:
        B = default_B(n)
    snk = sum(1 for v in range(n) if not any(adj[v]))
    src = sum(1 for v in range(n) if not any(adj[u][v] for u in range(n)))
    if src < snk:
        adj = [[adj[v][u] for v in range(n)] for u in range(n)]
        s, t = t, s
        snk = src
    m = Machine(adj, 1, t, B)
    val, cb, p = m.count(s, snk + 1)
    assert val <= snk
    return cb >= 1, p, m.maxlevel + 1


def stcon_total_all(adj, k=1, B=None):
    """Same decision procedure as stcon_total, evaluated for all (s,t) at once.  Returns an
    n x n 0/1 matrix acc[s][t] (all zero if a global rejection is reached)."""
    n = len(adj)
    zero = [[0] * n for _ in range(n)]
    if k == 0:
        return zero
    if B is None:
        B = default_B(n)
    snk = sum(1 for v in range(n) if not any(adj[v]))
    src = sum(1 for v in range(n) if not any(adj[u][v] for u in range(n)))
    if snk == 0 or src == 0:
        return zero
    rev = src < snk
    if rev:
        adj = [[adj[v][u] for v in range(n)] for u in range(n)]
        snk = src
    K0 = k * snk + 1
    cb = [[0] * n for _ in range(n)]
    for b in range(n):
        m = Machine(adj, k, b, B)
        for a in range(n):
            try:
                val, c, p = m.count(a, K0)
            except Reject:
                return zero
            if val >= K0:
                return zero
            cb[a][b] = c
    return [[int((cb[t][s] if rev else cb[s][t]) >= 1) for t in range(n)] for s in range(n)]
