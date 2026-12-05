"""Leaf-budget recursion for the rooted languages RootFew_k (Theorem 12.11).

Total decider: K0 = k * (number of sinks of G) + 1; for every target b run count(s, K0).
Promise decider: under N(s,v) <= k for all v, run count(s, K) for K = 2, 4, 8, ... until it
returns an exact value; then the cap K is at most 2 k * (number of sinks reachable from s).
Both are checked against brute-force walk counts from s (with cycle detection).
"""
import sys, os, random, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leafrec import Machine, Reject


def counts_from(adj, s, k):
    """(valid, N(s,.)) where valid means no cycle reachable from s and N(s,v) <= k for all v."""
    n = len(adj)
    reach, stack = {s}, [s]
    while stack:
        u = stack.pop()
        for v in range(n):
            if adj[u][v] and v not in reach:
                reach.add(v); stack.append(v)
    # cycle reachable from s?  Kahn on the induced subgraph
    indeg = {v: sum(1 for u in reach if adj[u][v]) for v in reach}
    order, q = [], [v for v in reach if indeg[v] == 0]
    while q:
        u = q.pop(); order.append(u)
        for v in reach:
            if adj[u][v]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    if len(order) < len(reach):
        return False, None
    N = [0] * n
    N[s] = 1
    for u in order:
        for v in reach:
            if adj[u][v]:
                N[v] += N[u]
    return max(N) <= k, N


def rootfew_total(adj, s, t, k, B):
    n = len(adj)
    snk = sum(1 for v in range(n) if not any(adj[v]))
    if snk == 0:
        return False
    K0 = k * snk + 1
    ans = None
    for b in range(n):
        try:
            val, cb, _ = Machine(adj, k, b, B).count(s, K0)
        except Reject:
            return False
        if val >= K0:
            return False
        if b == t:
            ans = cb >= 1
    return ans


def rootfew_promise(adj, s, t, k, B):
    n = len(adj)
    K = 2
    while True:
        m = Machine(adj, k, t, B)
        val, cb, _ = m.count(s, K)
        if val < K:
            return cb >= 1, K, val
        K *= 2


def rooted_instance(n, k, rng):
    """Random graph whose forward cone of s = 0 satisfies the rooted bound; the rest arbitrary."""
    while True:
        cone = rng.randint(1, n)
        adj = [[0] * n for _ in range(n)]
        # outside part: arbitrary, cyclic allowed, arcs into the cone allowed
        p = rng.choice([0.2, 0.35, 0.5])
        for u in range(cone, n):
            for v in range(n):
                if rng.random() < p:
                    adj[u][v] = 1
        # cone part: acyclic arcs u < v inside the cone, added while the bound holds
        pairs = [(u, v) for u in range(cone) for v in range(u + 1, cone)]
        rng.shuffle(pairs)
        for (u, v) in pairs:
            adj[u][v] = 1
            ok, N = counts_from(adj, 0, k)
            reach = [x for x in range(n) if N and N[x] > 0] if ok else []
            if not ok or any(x >= cone for x in reach):
                adj[u][v] = 0
        ok, N = counts_from(adj, 0, k)
        if ok:
            return adj


def main():
    rng = random.Random(7)
    t0 = time.time()
    tot = prom = 0
    for n in (1, 2, 3, 4):
        for bits in range(1 << (n * n)):
            adj = [[(bits >> (u * n + v)) & 1 for v in range(n)] for u in range(n)]
            for k in (1, 2):
                for s in range(n):
                    valid, N = counts_from(adj, s, k)
                    for t in range(n):
                        truth = bool(valid and N[t] >= 1)
                        for B in ((2, 3) if n <= 3 else (2,)):
                            if rootfew_total(adj, s, t, k, B) != truth:
                                print('MISMATCH total', adj, s, t, k, B); sys.exit(1)
                            tot += 1
                            if valid:
                                got, K, val = rootfew_promise(adj, s, t, k, B)
                                snk = sum(1 for v in range(n) if N[v] and not any(adj[v]))
                                if got != truth or K > max(2, 2 * k * snk):
                                    print('MISMATCH promise', adj, s, t, k, B, K); sys.exit(1)
                                prom += 1
        print('all digraphs with loops on %d vertices: total %d, promise %d, %.1f s' % (n, tot, prom, time.time() - t0))
    for trial in range(3000):
        n = rng.randint(5, 9)
        k = rng.choice([1, 1, 2, 3])
        adj = rooted_instance(n, k, rng)
        if rng.random() < 0.3:  # perturb: may break the rooted bound
            u, v = rng.randrange(n), rng.randrange(n)
            adj[u][v] ^= 1
        valid, N = counts_from(adj, 0, k)
        for t in range(n):
            truth = bool(valid and N[t] >= 1)
            for B in (2, 3):
                if rootfew_total(adj, 0, t, k, B) != truth:
                    print('MISMATCH total', adj, t, k, B); sys.exit(1)
                tot += 1
                if valid:
                    got, K, val = rootfew_promise(adj, 0, t, k, B)
                    snk = sum(1 for v in range(n) if N[v] and not any(adj[v]))
                    if got != truth or K > max(2, 2 * k * snk):
                        print('MISMATCH promise', adj, t, k, B, K); sys.exit(1)
                    prom += 1
    print('random rooted instances n=5..9 (30%% perturbed): total %d, promise %d, %.1f s' % (tot, prom, time.time() - t0))
    print('0 mismatches')


if __name__ == '__main__':
    main()
