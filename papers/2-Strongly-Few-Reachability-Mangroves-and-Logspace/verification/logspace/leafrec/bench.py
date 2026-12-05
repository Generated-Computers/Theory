"""Random mangroves with few sinks (or few sources), n up to ~200: correctness of the promise
algorithm against brute force, and peak bits vs. the bound levels*(B + c log n)."""
import sys, os, random, math, time, bisect
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leafrec
from leafrec import reach_promise, stcon_total, default_B, bw
from test import walkcounts, lam


# faster input access (read-only adjacency lists stored on the machine; space model unchanged)
_orig_init = leafrec.Machine.__init__
def _init(self, adj, k, target, B):
    _orig_init(self, adj, k, target, B)
    self.adjl = [[u for u in range(len(adj)) if adj[w][u]] for w in range(len(adj))]
def nxt(self, w, after):
    lst = self.adjl[w]
    i = bisect.bisect_right(lst, after)
    return lst[i] if i < len(lst) else None
leafrec.Machine.__init__ = _init
leafrec.Machine.nxt = nxt
class _D(dict):
    def clear(self): pass
ADJL = _D()


def random_mangrove(n, nsinks, pchain=0.5):
    """Vertices created in reverse topological order; vertex i gets out-neighbours among
    earlier vertices with pairwise disjoint forward cones (so it stays a mangrove)."""
    cones = []
    out = []
    for i in range(n):
        if i < nsinks:
            cones.append({i}); out.append([]); continue
        if random.random() < pchain:
            cand = [i - 1]
        else:
            cand = random.sample(range(i), min(i, random.choice([1, 2, 2, 3, 4, 6])))
        chosen, used = [], set()
        for u in cand:
            if not (cones[u] & used):
                chosen.append(u); used |= cones[u]
        cones.append(used | {i}); out.append(chosen)
    perm = list(range(n)); random.shuffle(perm)
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for u in out[i]:
            adj[perm[i]][perm[u]] = 1
    return adj


def predicted_levels(K0, B):
    L, K = 1, K0
    while K > B:
        K = -(-K // B); L += 1
    return L


def main():
    random.seed(7)
    rows = []
    t0 = time.time()
    worst_ratio = 0
    for n in (20, 50, 100, 200):
        for nsinks in (1, 2, 4, 8, 16, 32, 64, 128):
            if nsinks >= n:
                continue
            for rev in (False, True):
                adj = random_mangrove(n, nsinks)
                if rev:
                    adj = [[adj[v][u] for v in range(n)] for u in range(n)]
                N = walkcounts(adj)
                assert N is not None and max(map(max, N)) <= 1
                B = default_B(n)
                lm = lam(adj)
                peak, lev = 0, 0
                pairs = [(random.randrange(n), random.randrange(n)) for _ in range(6)]
                # include reachable pairs
                for _ in range(6):
                    s = random.randrange(n)
                    reach = [t for t in range(n) if N[s][t]]
                    pairs.append((s, random.choice(reach)))
                for s, t in pairs:
                    got, p, l = reach_promise(adj, s, t, B)
                    assert got == (N[s][t] == 1), (n, nsinks, s, t)
                    peak, lev = max(peak, p), max(lev, l)
                ADJL.clear()
                K0 = lm + 1
                pl = predicted_levels(K0, B)
                frame = leafrec.Machine(adj, 1, 0, B).fixed_bits(K0) + B
                bound = pl * frame
                logn = math.log2(n)
                rows.append((n, lm, B, lev, pl, peak, bound, lm + logn))
                assert lev <= pl and peak <= bound
                print('n=%3d lambda=%3d B=%2d levels=%d (pred %d) peak_bits=%5d  bound=%5d  '
                      'peak/log2n=%.1f  (1+log lam/loglog n)=%.2f' %
                      (n, lm, B, lev, pl, peak, bound, peak / logn,
                       1 + math.log2(lm + 1) / math.log2(logn)), round(time.time() - t0), 's',
                      flush=True)
    # total version on a few mid-size inputs, incl. non-mangroves
    for trial in range(30):
        n = random.choice([12, 20, 30])
        adj = random_mangrove(n, random.choice([1, 2, 3, 5]))
        if trial % 2:
            u, v = random.sample(range(n), 2); adj[u][v] = 1
        N = walkcounts(adj)
        s, t = random.randrange(n), random.randrange(n)
        exp = N is not None and max(map(max, N)) <= 1 and N[s][t] == 1
        got, p, l = stcon_total(adj, s, t, 1)
        ADJL.clear()
        assert bool(got) == exp
    print('total-language random checks n<=30 OK')


if __name__ == '__main__':
    main()
