"""Rooted promise defeats the effective pseudoinverse of the counting Laplacian.

Graph G_{m,r}: arc s -> t; outside the forward cone of s, w -> (m diamonds) -> z,
z -> c_1..c_r -> t.  Rooted promise: N(s,v) <= 1 for all v.  Let y = row w of L^{-1}
(walk counts from w), u = y/|y|.  Then |L^T u| = 1/|y|, so for any threshold zeta the
component of u on singular directions >= zeta is at most delta = 1/(zeta |y|), and
  L^+_zeta(s,t) <= eta + eta^2,  eta = sqrt(1 - (u_t - delta)^2),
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
    eta = math.sqrt(max(0.0, 1 - (ut - delta)**2))
    return n, ut * ut, delta, eta + eta * eta

for m, r in [(40, 2000), (60, 2000), (80, 5000), (120, 5000)]:
    n, ut2, d, b = bound(m, r)
    print('m=%3d r=%4d n=%5d  u_t^2=%.5f  delta=%.1e  L+_zeta(s,t) <= %.4f   (true N(s,t) = 1)' % (m, r, n, ut2, d, b))
