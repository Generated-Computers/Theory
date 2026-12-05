"""Deep recursion: force small B on mangroves up to n=150 (correctness + levels + space)."""
import sys, os, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bench, leafrec
from bench import random_mangrove, predicted_levels
from leafrec import reach_promise
from test import walkcounts, lam
random.seed(11)
t0=time.time()
for n in (30, 60, 100, 150):
    for nsinks in (3, 10, 25, 60, 120):
        if nsinks >= n: continue
        adj = random_mangrove(n, nsinks, pchain=0.3)
        if random.random() < 0.5:
            adj = [[adj[v][u] for v in range(n)] for u in range(n)]
        N = walkcounts(adj); lm = lam(adj)
        for B in (2, 3, 5):
            peak = lev = 0
            for _ in range(10):
                s = random.randrange(n)
                t = random.choice([random.randrange(n), random.choice([x for x in range(n) if N[s][x]])])
                got, p, l = reach_promise(adj, s, t, B)
                assert got == (N[s][t] == 1)
                peak, lev = max(peak, p), max(lev, l)
            pl = predicted_levels(lm + 1, B)
            frame = leafrec.Machine(adj, 1, 0, B).fixed_bits(lm + 1) + B
            assert lev <= pl and peak <= pl * frame
            print('n=%3d lam=%3d B=%d levels=%d pred=%d peak=%4d bound=%4d' % (n, lm, B, lev, pl, peak, pl*frame), round(time.time()-t0), flush=True)
print('OK')
