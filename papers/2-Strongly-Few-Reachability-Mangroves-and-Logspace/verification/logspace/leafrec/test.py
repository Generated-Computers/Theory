import sys, os, random, itertools, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leafrec import stcon_total, stcon_total_all, reach_promise, Machine, Reject


def walkcounts(adj):
    """N[u][v] or None if cyclic."""
    n = len(adj)
    indeg = [sum(adj[u][v] for u in range(n)) for v in range(n)]
    order, st = [], [v for v in range(n) if indeg[v] == 0]
    indeg = indeg[:]
    while st:
        v = st.pop(); order.append(v)
        for u in range(n):
            if adj[v][u]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    st.append(u)
    if len(order) < n:
        return None
    N = [[0] * n for _ in range(n)]
    for v in reversed(order):
        N[v][v] = 1
        for u in range(n):
            if adj[v][u]:
                for w in range(n):
                    N[v][w] += N[u][w]
    return N


def truth(adj, s, t, k):
    N = walkcounts(adj)
    if N is None:
        return False
    if max(max(r) for r in N) > k:
        return False
    return N[s][t] >= 1


def is_mangrove(adj):
    N = walkcounts(adj)
    return N is not None and max(max(r) for r in N) <= 1


def from_bits(n, bits, loops=True):
    adj = [[0] * n for _ in range(n)]
    i = 0
    for u in range(n):
        for v in range(n):
            if u == v and not loops:
                continue
            adj[u][v] = (bits >> i) & 1
            i += 1
    return adj


def lam(adj):
    n = len(adj)
    snk = sum(1 for v in range(n) if not any(adj[v]))
    src = sum(1 for v in range(n) if not any(adj[u][v] for u in range(n)))
    return min(snk, src)


def check_graph(adj, k, Bs, stats, promise=False, single=False):
    n = len(adj)
    T = [[int(truth(adj, s, t, k)) for t in range(n)] for s in range(n)]
    for B in Bs:
        got = stcon_total_all(adj, k, B)
        if got != T:
            print('MISMATCH total-all', adj, k, B, got, T); sys.exit(1)
        stats['total'] += n * n
        if single:
            s, t = random.randrange(n), random.randrange(n)
            g1 = stcon_total(adj, s, t, k, B)[0]
            if bool(g1) != bool(T[s][t]):
                print('MISMATCH total', adj, s, t, k, B); sys.exit(1)
        if promise:
            for s in range(n):
                for t in range(n):
                    if reach_promise(adj, s, t, B)[0] != bool(T[s][t]):
                        print('MISMATCH promise', adj, s, t, B); sys.exit(1)
                    stats['promise'] += 1


def main():
    random.seed(1)
    stats = {'total': 0, 'promise': 0}
    t0 = time.time()
    # 1. all digraphs (loops allowed) on n<=3, k in {1,2}; n=4 k=1
    for n in (1, 2, 3):
        for bits in range(1 << (n * n)):
            adj = from_bits(n, bits)
            for k in (1, 2):
                check_graph(adj, k, (2, 3), stats, promise=(k == 1 and is_mangrove(adj)))
    print('n<=3 all digraphs done', stats, round(time.time() - t0, 1))
    n = 4
    for bits in range(1 << 16):
        adj = from_bits(n, bits)
        for k in (1, 2):
            check_graph(adj, k, (2,), stats, promise=(k == 1 and is_mangrove(adj)))
    print('n=4 all 65536 digraphs incl. loops (superset of loopless), k=1,2, B=2 done', stats, round(time.time() - t0, 1))
    # 2. all labelled DAGs-with-any-labelling that are mangroves, n=5 (labelled exhaustive)
    for n in (5, 6):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        seen = 0
        perms = list(itertools.permutations(range(n))) if n == 5 else None
        for bits in range(1 << len(pairs)):
            up = [[0] * n for _ in range(n)]
            for i, (u, v) in enumerate(pairs):
                if bits >> i & 1:
                    up[u][v] = 1
            if not is_mangrove(up):
                continue
            seen += 1
            plist = perms if n == 5 else [tuple(random.sample(range(n), n)) for _ in range(2)]
            if n == 5:
                plist = random.sample(perms, 6)  # 6 random labellings of each
            for p in plist:
                adj = [[up[p.index(a)][p.index(b)] for b in range(n)] for a in range(n)]
                check_graph(adj, 1, (2, 3), stats, promise=True)
        print('n=%d: %d upper-triangular mangroves (all DAG shapes), relabelled; done' % (n, seen),
              stats, round(time.time() - t0, 1))
    # 3. random digraphs n=5..7 (near-mangroves, cyclic, k=2)
    for trial in range(2000):
        n = random.randint(5, 7)
        p = random.choice([0.15, 0.25, 0.4])
        adj = [[1 if random.random() < p else 0 for _ in range(n)] for _ in range(n)]
        if random.random() < 0.7:  # make acyclic mostly
            perm = random.sample(range(n), n)
            adj = [[adj[u][v] if perm[u] < perm[v] else 0 for v in range(n)] for u in range(n)]
            if random.random() < 0.1:
                u, v = random.sample(range(n), 2); adj[u][v] = 1; adj[v][u] = 1
        k = random.choice([1, 1, 2, 3])
        check_graph(adj, k, (2, 4), stats, promise=(k == 1 and is_mangrove(adj)), single=True)
    print('random digraphs n=5..7 done', stats, round(time.time() - t0, 1))


if __name__ == '__main__':
    main()
