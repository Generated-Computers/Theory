"""Check of Proposition 7.11 (the estimate carries no information), pure Python.

G1: w = x_0, m diamonds x_i -> a_i, b_i -> x_{i+1}; arcs x_m -> c_j -> t (j < r), x_m -> z,
    x_m -> q_l (l < r - 3); and s -> c_0, s -> z.  So N(s, v) <= 1 for all v and N(s, t) = 1.
G0: G1 without the two arcs at s, so s is isolated and N(s, t) = 0.

Checked, for each (m, r):
  (1) the identity |y|^2 - y_t <x, y> = -1 for y = N(x_0, .) and x = N(s, .), in exact integers;
  (2) the matrix R = N - alpha beta^T of the proof has |R|_F^2 <= n + r + 3 (exact dyadic arithmetic),
      and the second smallest singular value of L = I - A is at least 1/|R|_F;
  (3) eta = |P u| <= |R|_F theta, where u = y/|y|, theta = 1/|y| and P = I - u_n u_n^T;
  (4) for several regularized inverses f and thresholds zeta in [theta, 1/|R|_F], the entry
      L^f(s, t) of G1 is at most the bound of the proof,
        2 C theta/zeta + theta^2 + 2 eta + 2 eps (sqrt(2/(r+2)) + eta),
      and the entry of G0 is 0.
One-sided Jacobi SVD (accurate for tiny singular values), from svd_check.py.  For comparison the
last line of each block prints the entry on the graph of Proposition 7.10(a) with the same m and r
(arc s -> t instead of the dead ends), which is about (r + 2)/(r^2 + r + 2).
"""
import math, random, sys
from fractions import Fraction
from svd_check import svd


def graph(m, r, variant):
    """variant: 'G1', 'G0', or 'old' (the graph of Proposition 7.10(a))."""
    names = ['s', 't'] + ['x%d' % i for i in range(m + 1)] + ['a%d' % i for i in range(m)] \
        + ['b%d' % i for i in range(m)] + ['c%d' % j for j in range(r)]
    if variant != 'old':
        names += ['z'] + ['q%d' % l for l in range(r - 3)]
    ix = {v: i for i, v in enumerate(names)}
    n = len(names)
    E = [[0] * n for _ in range(n)]
    def arc(u, v): E[ix[u]][ix[v]] = 1
    for i in range(m):
        for c in 'ab':
            arc('x%d' % i, '%s%d' % (c, i)); arc('%s%d' % (c, i), 'x%d' % (i + 1))
    for j in range(r):
        arc('x%d' % m, 'c%d' % j); arc('c%d' % j, 't')
    if variant == 'old':
        arc('s', 't')
    else:
        arc('x%d' % m, 'z')
        for l in range(r - 3):
            arc('x%d' % m, 'q%d' % l)
        if variant == 'G1':
            arc('s', 'c0'); arc('s', 'z')
    return E, ix, n


def walk_matrix(E, n):
    """N[u][v] = number of walks from u to v (E acyclic), exact integers."""
    order, seen = [], [False] * n
    def visit(u):
        seen[u] = True
        for v in range(n):
            if E[u][v] and not seen[v]:
                visit(v)
        order.append(u)                       # reverse topological order
    for u in range(n):
        if not seen[u]:
            visit(u)
    N = [[0] * n for _ in range(n)]
    for u in order:                           # successors are finished before u
        N[u][u] = 1
        for v in range(n):
            if E[u][v]:
                for w in range(n):
                    N[u][w] += N[v][w]
    return N


def entry(sig, U, V, f, a, b):
    return sum(f(sig[j]) * V[j][a] * U[j][b] for j in range(len(sig)))


def filters(zeta, smax, rng):
    eps_p = 1e-3
    D = math.ceil((smax / zeta) ** 2 * math.log(1 / eps_p))
    lam = 0.04
    return [
        ('truncated SVD', lambda x: 1 / x if x >= zeta else 0.0, 0.0, 0.0, zeta),
        ('fuzzy threshold [z,2z)', lambda x: 1 / x if x >= 2 * zeta else
            (rng.choice([0.0, 1 / x]) if x >= zeta else 0.0), 0.0, 2.0, 2 * zeta),
        ('Tikhonov eps=0.04', lambda x: x / (x * x + lam * zeta * zeta), lam / (1 + lam), 1 / (2 * math.sqrt(lam)), zeta),
        ('polynomial eps=1e-3', lambda x: (1 - (1 - (x / smax) ** 2) ** D) / x, eps_p,
            math.sqrt(math.log(1 / eps_p)) + 1, zeta),
    ]


def run(m, r):
    ok = True
    E, ix, n = graph(m, r, 'G1')
    s, t, w, xm = ix['s'], ix['t'], ix['x0'], ix['x%d' % m]
    N = walk_matrix(E, n)
    y, x = N[w], N[s]
    ident = sum(v * v for v in y) - y[t] * sum(a * b for a, b in zip(x, y))
    ok &= ident == -1 and sum(x) == 4 and max(x) == 1 and x[t] == 1
    # (2) R = N - alpha beta^T with alpha_v = N(v, x_m), beta = 2^-m y, in exact dyadic arithmetic
    RF2 = sum((N[v][u] - Fraction(N[v][xm] * y[u], 2 ** m)) ** 2 for v in range(n) for u in range(n))
    ok &= RF2 <= n + r + 3
    RF = math.sqrt(RF2)
    Lm = [[(1.0 if i == j else 0.0) - E[i][j] for j in range(n)] for i in range(n)]
    sig, U, V, sweeps, off = svd(Lm)
    order = sorted(range(n), key=lambda j: sig[j])
    jn, sig2 = order[0], sig[order[1]]
    ok &= sig2 >= 1 / RF
    ylen = math.sqrt(sum(v * v for v in y)); theta = 1 / ylen
    u = [v / ylen for v in y]
    cu = sum(a * b for a, b in zip(U[jn], u))
    eta = math.sqrt(max(0.0, 1 - cu * cu))
    ok &= eta <= RF * theta and sig[jn] <= theta * (1 + 1e-9)
    print('m=%d r=%d n=%d  identity |y|^2 - y_t<x,y> = %d  |R|_F^2 = %.3f <= n+r+3 = %d  sigma_2 = %.3f >= 1/|R|_F = %.3f'
          % (m, r, n, ident, float(RF2), n + r + 3, sig2, 1 / RF))
    print('    sigma_min = %.2e <= theta = %.2e   eta = %.2e <= |R|_F theta = %.2e   (sweeps %d, off %.0e)'
          % (sig[jn], theta, eta, RF * theta, sweeps, off))
    E0, ix0, _ = graph(m, r, 'G0')
    sig0, U0, V0, _, _ = svd([[(1.0 if i == j else 0.0) - E0[i][j] for j in range(n)] for i in range(n)])
    Eo, ixo, no = graph(m, r, 'old')
    sigo, Uo, Vo, _, _ = svd([[(1.0 if i == j else 0.0) - Eo[i][j] for j in range(no)] for i in range(no)])
    smax = max(sig)
    for zeta in [z for z in (0.1, 0.01, 0.001) if theta < z <= 1 / RF]:
        rng = random.Random(1)
        for name, f, eps, C, z1 in filters(zeta, smax, rng):
            if z1 > 1 / RF:                   # the filter's own threshold must lie in the range
                continue
            v1 = entry(sig, U, V, f, s, t)
            v0 = entry(sig0, U0, V0, f, ix0['s'], ix0['t'])
            bound = 2 * C * theta / z1 + theta ** 2 + 2 * RF * theta \
                + 2 * eps * (math.sqrt(2 / (r + 2)) + RF * theta)
            good = abs(v1) <= bound and abs(v0) <= 1e-12
            ok &= good
            print('    zeta=%-6g %-24s G1: %+.3e  bound %.3e   G0: %+.1e  %s'
                  % (zeta, name, v1, bound, v0, 'ok' if good else 'FAIL'))
        vo = entry(sigo, Uo, Vo, lambda x: 1 / x if x >= zeta else 0.0, ixo['s'], ixo['t'])
        print('    zeta=%-6g graph of Prop. 7.10(a), truncated: %+.4f  ((r+2)/(r^2+r+2) = %.4f)'
              % (zeta, vo, (r + 2) / (r * r + r + 2)))
    return ok


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    allok = True
    for (m, r) in [(8, 8), (10, 10), (12, 12), (12, 20)]:
        allok &= run(m, r)
        sys.stdout.flush()
    print('all inequalities hold' if allok else 'SOME CHECK FAILED')
