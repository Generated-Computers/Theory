"""Real-SVD check of the regularized-inverse barrier (Proposition 7.10(a)), pure Python.

Graph G_{m,r}: arc s -> t; disjoint from s: w = x_0, m diamonds x_i -> a_i, b_i -> x_{i+1},
arcs x_m -> c_j -> t (j < r).  N(s,v) <= 1 for all v, N(s,t) = 1.
One-sided Jacobi SVD of L = I - A (accurate for tiny singular values); then
L^f(s,t) = sum_j f(sigma_j) <e_s, v_j> <u_j, e_t> for several regularized inverses f, and the
bound of Claims 1 and 2 in the proof, with |x| = |e_s + e_t| = sqrt 2 and kappa = 1 - u_t^2:
  |L^f(s,t)| <= sqrt2 * ((1 + eps) sqrt(kappa + 2 delta) + C (delta + sqrt(kappa))).
The bound is printed with the eps and C of each filter; it is not tight.
"""
import math, random, sys


def graph(m, r):
    names = ['s', 't'] + ['x%d' % i for i in range(m + 1)] + ['a%d' % i for i in range(m)] \
        + ['b%d' % i for i in range(m)] + ['c%d' % j for j in range(r)]
    ix = {v: i for i, v in enumerate(names)}
    n = len(names)
    A = [[0.0] * n for _ in range(n)]
    def arc(u, v): A[ix[u]][ix[v]] = 1.0
    arc('s', 't')
    for i in range(m):
        for c in 'ab':
            arc('x%d' % i, '%s%d' % (c, i)); arc('%s%d' % (c, i), 'x%d' % (i + 1))
    for j in range(r):
        arc('x%d' % m, 'c%d' % j); arc('c%d' % j, 't')
    return A, ix['s'], ix['t'], ix['x0'], n


def svd(Lm):
    """One-sided Jacobi: sigma, U rows, V rows with L = sum_j sigma_j u_j v_j^T."""
    n = len(Lm)
    B = [[Lm[i][j] for i in range(n)] for j in range(n)]
    V = [[1.0 if i == j else 0.0 for i in range(n)] for j in range(n)]
    for sweep in range(80):
        off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                bp, bq = B[p], B[q]
                al = sum(x * x for x in bp); be = sum(x * x for x in bq)
                ga = sum(x * y for x, y in zip(bp, bq))
                if al == 0 or be == 0 or abs(ga) <= 1e-16 * math.sqrt(al * be):
                    continue
                off = max(off, abs(ga) / math.sqrt(al * be))
                z = (be - al) / (2 * ga)
                t = (1.0 if z >= 0 else -1.0) / (abs(z) + math.sqrt(1 + z * z))
                c = 1 / math.sqrt(1 + t * t); s_ = c * t
                B[p] = [c * x - s_ * y for x, y in zip(bp, bq)]
                B[q] = [s_ * x + c * y for x, y in zip(bp, bq)]
                vp, vq = V[p], V[q]
                V[p] = [c * x - s_ * y for x, y in zip(vp, vq)]
                V[q] = [s_ * x + c * y for x, y in zip(vp, vq)]
        if off < 1e-15:
            break
    sig = [math.sqrt(sum(x * x for x in b)) for b in B]
    U = [[x / sg for x in b] for b, sg in zip(B, sig)]
    return sig, U, V, sweep, off


def run(m, r, zeta, seed=1):
    A, s, t, w, n = graph(m, r)
    Lm = [[(1.0 if i == j else 0.0) - A[i][j] for j in range(n)] for i in range(n)]
    sig, U, V, sweeps, off = svd(Lm)
    # sanity: L^{-1}(s,t) from the SVD, and reconstruction error
    inv_st = sum(V[j][s] * U[j][t] / sig[j] for j in range(n))
    rec = max(abs(sum(U[j][i] * sig[j] * V[j][k] for j in range(n)) - Lm[i][k])
              for i in range(n) for k in range(n))
    smax = max(sig)
    rng = random.Random(seed)
    eps_cheb = 0.05
    D = math.ceil((smax / zeta) ** 2 * math.log(1 / eps_cheb))
    filters = {
        # name: (f, eps, C) with |sigma f - 1| <= eps on sigma >= zeta1, |f| <= C/zeta1 below zeta1
        'truncated SVD': (lambda x: 1 / x if x >= zeta else 0.0, 0.0, 0.0, zeta),
        'fuzzy threshold [z,2z)': (lambda x: 1 / x if x >= 2 * zeta else (rng.choice([0.0, 1 / x]) if x >= zeta else 0.0), 0.0, 2.0, 2 * zeta),
        'Tikhonov lambda=0.2z': (lambda x: x / (x * x + (0.2 * zeta) ** 2), 0.04 / (1 + 0.04), 2.5, zeta),
        'polynomial (1-(1-x^2/Z^2)^D)/x': (lambda x: (1 - (1 - (x / smax) ** 2) ** D) / x, eps_cheb, None, zeta),
    }
    ylen = math.sqrt((4 ** m) * (r * r + r) + sum(4 ** i for i in range(m + 1)) + 2 * sum(4 ** i for i in range(m)))
    ut2 = (r * 2 ** m) ** 2 / ylen ** 2
    print('m=%d r=%d n=%d  sweeps=%d off=%.1e recon=%.1e  sigma_min=%.2e sigma_max=%.2f  L^-1(s,t)=%.6f' %
          (m, r, n, sweeps, off, rec, min(sig), smax, inv_st))
    for name, (f, eps, C, z1) in filters.items():
        val = sum(f(sig[j]) * V[j][s] * U[j][t] for j in range(n))
        if C is None:  # sup of |f| zeta below zeta for the polynomial filter, measured on a grid
            C = max(abs(f(z1 * k / 2000)) * z1 for k in range(1, 2001))
            # and eps measured on [zeta, smax]
            eps = max(abs(x * f(x) - 1) for x in [z1 + (smax - z1) * k / 4000 for k in range(4001)])
        delta = 1 / (z1 * ylen)
        kappa = 1 - ut2
        bound = math.sqrt(2) * ((1 + eps) * min(1.0, math.sqrt(kappa + 2 * delta)) + C * (delta + math.sqrt(kappa)))
        print('   %-32s L^f(s,t) = %+.4f   proof bound %.4f   (eps=%.3f, C=%.2f)' % (name, val, bound, eps, C))


if __name__ == '__main__':
    for (m, r, zeta) in [(10, 40, 0.01), (12, 100, 0.01)]:
        run(m, r, zeta)
        sys.stdout.flush()
