"""Rooted promise defeats the effective pseudoinverse of the counting Laplacian.

Graph G_{m,r}: arc s -> t; outside the forward cone of s, w -> (m diamonds) -> z,
z -> c_1..c_r -> t.  Rooted promise: N(s,v) <= 1 for all v.  Let y = row w of L^{-1}
(walk counts from w), u = y/|y|.  Then |L^T u| = 1/|y|, so delta = 1/(zeta |y|), and the
Claims 1 and 2 in the proof of Proposition 7.10(a), with eps = C = 0 for the truncated inverse and
x = e_s + e_t, |x| = sqrt 2, gives
  L^+_zeta(s,t) <= sqrt2 * sqrt(kappa + 2 delta),  kappa = 1 - u_t^2,
while L^{-1}(s,t) = N(s,t) = 1.  Exact integer counts, no linear algebra needed.
"""
import math

def bound(m, r, poly_deg=4, c=10):
    n = 1 + 1 + (m + 1) + 2 * m + r + 1          # s, w=x_0.., a_i, b_i, c_j, t  (x_m = z)
    y2 = sum(4**i for i in range(m + 1)) + 2 * sum(4**i for i in range(m)) + r * 4**m + r * r * 4**m
    yt = r * 2**m
    ut = yt / math.sqrt(y2)
    zeta = 1 / (c * n**poly_deg)                  # AE: zeta = 1/(10 n^2 p(n)^2); p(n)=n gives n^4
    delta = 1 / (zeta * math.sqrt(y2))
    kappa = 1 - ut * ut
    return n, ut * ut, delta, math.sqrt(2) * min(1.0, math.sqrt(kappa + 2 * delta))

for m, r in [(40, 2000), (60, 2000), (80, 5000), (120, 5000)]:
    n, ut2, d, b = bound(m, r)
    print('m=%3d r=%4d n=%5d  u_t^2=%.5f  delta=%.1e  L+_zeta(s,t) <= %.4f   (true N(s,t) = 1)' % (m, r, n, ut2, d, b))
