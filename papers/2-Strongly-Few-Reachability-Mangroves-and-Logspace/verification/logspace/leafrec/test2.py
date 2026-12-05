import sys, os, random, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test import check_graph, from_bits, is_mangrove
random.seed(5); t0 = time.time(); stats = {'total': 0, 'promise': 0}
# (a) all 2^20 loopless digraphs on 5 vertices, total language, k=1, B=2
for bits in range(1 << 20):
    check_graph(from_bits(5, bits, loops=False), 1, (2,), stats)
print('n=5 all loopless digraphs (total, k=1, B=2)', stats, round(time.time()-t0), flush=True)
# (b) all upper-triangular mangroves on 7 vertices (every mangrove shape), one random labelling each
def gen(n):
    def rec(i, cones, outs):
        if i == n:
            yield outs; return
        # choose out-neighbours among 0..i-1 with pairwise disjoint cones (vertex i is above them)
        def pick(j, used, chosen):
            if j < 0:
                yield list(chosen); return
            yield from pick(j - 1, used, chosen)
            if not (cones[j] & used):
                chosen.append(j)
                yield from pick(j - 1, used | cones[j], chosen)
                chosen.pop()
        for ch in pick(i - 1, frozenset(), []):
            c = frozenset({i}).union(*[cones[j] for j in ch])
            yield from rec(i + 1, cones + [c], outs + [ch])
    yield from rec(0, [], [])
cnt = 0
for outs in gen(7):
    n = 7; cnt += 1
    p = random.sample(range(n), n)
    adj = [[0]*n for _ in range(n)]
    for i, ch in enumerate(outs):
        for j in ch: adj[p[i]][p[j]] = 1
    assert is_mangrove(adj)
    check_graph(adj, 1, (2,), stats, promise=(cnt % 3 == 0))
print('n=7: all %d upper-triangular mangroves' % cnt, stats, round(time.time()-t0), flush=True)
