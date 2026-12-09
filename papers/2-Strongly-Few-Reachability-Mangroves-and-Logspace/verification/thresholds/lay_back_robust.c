/* Usage: cc -O2 -o lay_back_robust lay_back_robust.c -lm && ./lay_back_robust m r
   Exact-SVD check of Proposition 7.12: the graphs G1, G0 of Proposition 7.11 under the backward
   promise, after the layering of Apers-Edenhofer.
   G1: s,t,z; chain x_0..x_m with diamonds x_i->a_i,b_i->x_{i+1}; x_m->c_j->t (j<r); x_m->q_l
   (l<r-3); x_m->z; s->c_0, s->z.  G0 = G1 without the two arcs at s.  For m = r the graph has
   n = 5m+1 vertices, as in the proposition.  H_i = G_i^R with s,t exchanged; the entry
   L^f((s_H,0),(t_H,n)) of L = I - A_lay(H_i) equals M^f((s,n),(t,0)) for M = L^T = I - A_R, where R
   has the arcs (i,l+1)->(j,l) for arcs i->j of G_i, l<=n-2, and (i,n)->(i,l), l<=n-1 (vertex names
   of G from here on).  The proof writes x = row (s,n) of N = M^{-1}, Y = row (x_0,D) of N with
   D = 2m+2, c = beta/|y|^2, w = e_(t,0) - cY, and
     M^f(a,b) = c<x,S_g Y> + <x,w> + sum_{sigma_j>=zeta}(g_j-1)<x,u_j><u_j,w>
                                   + sum_{sigma_j<zeta}(g_j-1)<x,u_j><u_j,w>,
   with <u_j,w> = sigma_j <v_j,Nw>.  Every identity and inequality of the proof is checked on the
   exact SVD (one-sided Jacobi), for four filters and several thresholds. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int nG, N, fails = 0;
static int vid(int v, int l) { return l * nG + v; }
static void check(const char *what, double lhs, double rhs) {
  int ok = lhs <= rhs * (1 + 1e-9) + 1e-12;
  if (!ok) fails++;
  printf("      %-46s %.4e <= %.4e  %s\n", what, lhs, rhs, ok ? "ok" : "FAIL");
}
static void same(const char *what, double a, double b) {
  int ok = fabs(a - b) <= 1e-9 * (1 + fabs(a) + fabs(b));
  if (!ok) fails++;
  printf("      %-46s %.10e = %.10e  %s\n", what, a, b, ok ? "ok" : "FAIL");
}

/* one-sided Jacobi on the columns of Mm (N x N, Mm[j*N+i] = column j): Mm V = U Sigma */
static void svd(double *B, double *V, double *sig, int *sweeps, double *offp) {
  for (int j = 0; j < N; j++) for (int i = 0; i < N; i++) V[(size_t)j * N + i] = (i == j);
  int sweep; double off = 1;
  for (sweep = 0; sweep < 200 && off > 1e-14; sweep++) {
    off = 0;
    for (int p = 0; p < N - 1; p++) for (int q = p + 1; q < N; q++) {
      double *bp = B + (size_t)p * N, *bq = B + (size_t)q * N, al = 0, be = 0, ga = 0;
      for (int i = 0; i < N; i++) { al += bp[i] * bp[i]; be += bq[i] * bq[i]; ga += bp[i] * bq[i]; }
      if (al == 0 || be == 0 || fabs(ga) <= 1e-16 * sqrt(al * be)) continue;
      double o = fabs(ga) / sqrt(al * be); if (o > off) off = o;
      double z = (be - al) / (2 * ga), t = (z >= 0 ? 1.0 : -1.0) / (fabs(z) + sqrt(1 + z * z));
      double c = 1 / sqrt(1 + t * t), s = c * t;
      for (int i = 0; i < N; i++) { double x = bp[i], y = bq[i]; bp[i] = c * x - s * y; bq[i] = s * x + c * y; }
      double *vp = V + (size_t)p * N, *vq = V + (size_t)q * N;
      for (int i = 0; i < N; i++) { double x = vp[i], y = vq[i]; vp[i] = c * x - s * y; vq[i] = s * x + c * y; }
    }
  }
  for (int j = 0; j < N; j++) { double a = 0; for (int i = 0; i < N; i++) a += B[(size_t)j * N + i] * B[(size_t)j * N + i];
    sig[j] = sqrt(a); for (int i = 0; i < N; i++) B[(size_t)j * N + i] /= sig[j]; }
  *sweeps = sweep; *offp = off;
}

int main(int argc, char **argv) {
  int m = atoi(argv[1]), r = atoi(argv[2]);
  nG = 3 + (m + 1) + 2 * m + r + (r - 3);
  int S = 0, T = 1, Z = 2, X = 3, Aa = X + m + 1, Bb = Aa + m, Cc = Bb + m, Q = Cc + r;
  int n = nG, D = 2 * m + 2; N = nG * (n + 1);
  int *E = calloc(nG * nG, sizeof(int));
  for (int i = 0; i < m; i++) { E[(X+i)*nG+Aa+i] = E[(X+i)*nG+Bb+i] = 1; E[(Aa+i)*nG+X+i+1] = E[(Bb+i)*nG+X+i+1] = 1; }
  for (int j = 0; j < r; j++) { E[(X+m)*nG+Cc+j] = 1; E[(Cc+j)*nG+T] = 1; }
  E[(X+m)*nG+Z] = 1; for (int l = 0; l < r - 3; l++) E[(X+m)*nG+Q+l] = 1;
  printf("m=%d r=%d n=|V(G)|=%d |V(lay)|=%d D=%d\n", m, r, n, N, D);
  int a = vid(S, n), b = vid(T, 0);
  for (int yes = 1; yes >= 0; yes--) {
    E[S*nG+Cc] = E[S*nG+Z] = yes;
    /* M = I - A_R, stored by columns for the Jacobi routine: Bm[j*N+i] = M(i,j) */
    double *Bm = calloc((size_t)N * N, sizeof(double));
    for (int i = 0; i < N; i++) Bm[(size_t)i * N + i] = 1;
    for (int l = 0; l <= n - 2; l++) for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++)
      if (E[i*nG+j]) Bm[(size_t)vid(j, l) * N + vid(i, l + 1)] -= 1;
    for (int l = 0; l <= n - 1; l++) for (int i = 0; i < nG; i++) Bm[(size_t)vid(i, l) * N + vid(i, n)] -= 1;
    /* N = M^{-1}: walk counts of R; every arc lowers the layer, so rows in increasing vid order */
    double *Nn = calloc((size_t)N * N, sizeof(double));
    for (int p = 0; p < N; p++) {
      Nn[(size_t)p * N + p] = 1;
      for (int c = 0; c < p; c++) if (Bm[(size_t)c * N + p] != 0)            /* arc p -> c */
        for (int d = 0; d < N; d++) Nn[(size_t)p * N + d] += Nn[(size_t)c * N + d];
    }
    double *U = Bm, *V = malloc((size_t)N * N * sizeof(double)), *sig = malloc(N * sizeof(double)); int sw; double off;
    svd(U, V, sig, &sw, &off);       /* M = sum sig_j u_j v_j^T, u_j = U[j], v_j = V[j] */
    if (off > 1e-14) { printf("      Jacobi did not converge\n"); fails++; }
    double smin = 1e300, smax = 0; for (int j = 0; j < N; j++) { if (sig[j] < smin) smin = sig[j]; if (sig[j] > smax) smax = sig[j]; }
    double inv = 0; for (int j = 0; j < N; j++) inv += V[(size_t)j * N + a] * U[(size_t)j * N + b] / sig[j];
    printf(" %s instance: sweeps=%d off=%.1e sigma_min=%.3e sigma_max=%.3f  M^{-1}((s,n),(t,0)) = %.6f (walks %.0f)\n",
           yes ? "G1 (yes)" : "G0 (no) ", sw, off, smin, smax, inv, Nn[(size_t)a * N + b]);
    double *x = Nn + (size_t)a * N;
    double xmax = 0; for (int v = 0; v < N; v++) if (x[v] > xmax) xmax = x[v];
    double xn2 = 0; for (int v = 0; v < N; v++) xn2 += x[v] * x[v];
    printf("      promise: max walks from (s,n) = %.0f;  |x|^2 = %.0f (4n-3 = %d)\n", xmax, xn2, 4 * n - 3);
    if (xmax > 1) fails++;
    if (!yes) {
      const char *nm[4] = {"truncated", "fuzzy", "Tikhonov", "polynomial"}; double worst = 0;
      double zs[3] = {0.1, 0.03, 0.01};
      for (int k = 0; k < 3; k++) for (int f_ = 0; f_ < 3; f_++) { double e = 0;
        for (int j = 0; j < N; j++) { double s = sig[j], f = f_ == 0 ? (s >= zs[k] ? 1 / s : 0) : f_ == 1 ? (s >= 2 * zs[k] ? 1 / s : 0) : s / (s * s + 0.04 * zs[k] * zs[k]);
          e += f * V[(size_t)j * N + a] * U[(size_t)j * N + b]; }
        if (fabs(e) > worst) worst = fabs(e); (void)nm; }
      printf("      no-instance: max |M^f((s,n),(t,0))| over 3 filters x 3 thresholds = %.1e\n", worst);
      if (worst > 1e-10) fails++;
      free(Bm); free(V); free(sig); free(Nn); continue;
    }
    if (xn2 != 4 * n - 3) fails++;
    /* the heavy row Y = row (x_0, D) and the identity */
    double *Y = Nn + (size_t)vid(X, D) * N;
    double y2 = 0, xY = 0; for (int v = 0; v < N; v++) { y2 += Y[v] * Y[v]; xY += x[v] * Y[v]; }
    double beta = Y[b], Bv = (r + 2) * pow(2, m), yy = (r * r + 2.0 * r) * pow(4, m) - 1;
    printf("      Y = row (x_0,%d): |Y|^2 = %.0f = (r^2+2r)4^m-1 = %.0f, Y_(t,0) = %.0f = r2^m, <x,Y> = %.0f = (r+2)2^m = %.0f\n",
           D, y2, yy, beta, xY, Bv);
    if (y2 != yy || beta != r * pow(2, m) || xY != Bv) fails++;
    printf("      identity beta<x,Y> - |Y|^2 = %.0f (should be 1)\n", beta * xY - y2);
    if (beta * xY - y2 != 1) fails++;
    double c = beta / y2, th2 = 1 / y2;
    double *w = malloc(N * sizeof(double)); for (int v = 0; v < N; v++) w[v] = -c * Y[v]; w[b] += 1;
    double xw = 0, wn2 = 0; for (int v = 0; v < N; v++) { xw += x[v] * w[v]; wn2 += w[v] * w[v]; }
    same("<x,w> = -theta^2", xw, -th2);
    same("|w|^2 = 1 - beta^2/|y|^2", wn2, 1 - beta * beta / y2);
    check("|w|^2 <= 2/(r+2)", wn2, 2.0 / (r + 2));
    /* Nw directly and from the formula for phi */
    double *Nw = calloc(N, sizeof(double)), nw2 = 0;
    for (int p = 0; p < N; p++) { double s = 0; for (int d = 0; d < N; d++) s += Nn[(size_t)p * N + d] * w[d]; Nw[p] = s; nw2 += s * s; }
    double ph = 0, P2 = pow(2, m);
    for (int i = 0; i <= m; i++) { double v = c * (pow(4, i) - 1) / pow(2, i); ph += v * v; }
    for (int i = 0; i < m; i++) { double v = c * (pow(2, i) - pow(2, -i - 1)); ph += 2 * v * v; }
    ph += r * pow(1 - c * (P2 + beta), 2) + (r - 2) * pow(c * P2, 2) + pow(1 - c * beta, 2);
    same("|Nw|^2 = 2 sum_v phi(v)^2 + 2 theta^4", nw2, 2 * ph + 2 * th2 * th2);
    check("|Nw|^2 <= 4/r + 2 theta^4", nw2, 4.0 / r + 2 * th2 * th2);
    double xn = sqrt(xn2), wn = sqrt(wn2), nwn = sqrt(nw2);
    /* <u_j,x>, <u_j,w>, <v_j,Nw> */
    double *ux = malloc(N * sizeof(double)), *uw = malloc(N * sizeof(double)), *uY = malloc(N * sizeof(double)), maxid = 0;
    for (int j = 0; j < N; j++) { double p1 = 0, p2 = 0, p3 = 0, p4 = 0;
      for (int v = 0; v < N; v++) { double u = U[(size_t)j * N + v]; p1 += u * x[v]; p2 += u * w[v]; p3 += u * Y[v]; p4 += V[(size_t)j * N + v] * Nw[v]; }
      ux[j] = p1; uw[j] = p2; uY[j] = p3; double e = fabs(p2 - sig[j] * p4); if (e > maxid) maxid = e; }
    printf("      max_j |<u_j,w> - sigma_j<v_j,Nw>| = %.1e\n", maxid);
    if (maxid > 1e-9) fails++;
    const char *names[4] = {"truncated SVD", "fuzzy threshold [z,2z)", "Tikhonov eps=0.04", "polynomial eps=0.05"};
    double zs[4] = {0.3, 0.1, 0.03, 0.01};
    srand(1);
    for (int k = 0; k < 4; k++) for (int f_ = 0; f_ < 4; f_++) {
      double zeta = zs[k], eps = 0, C = 0, z1 = zeta, epsP = 0.05;
      long Dp = (long)ceil(pow(smax / zeta, 2) * log(1 / epsP));
      double *g = malloc(N * sizeof(double)), direct = 0;
      for (int j = 0; j < N; j++) { double s = sig[j], f;
        if (f_ == 0) f = s >= zeta ? 1 / s : 0;
        else if (f_ == 1) f = s >= 2 * zeta ? 1 / s : (s >= zeta ? ((rand() & 1) ? 1 / s : 0) : 0);
        else if (f_ == 2) f = s / (s * s + 0.04 * zeta * zeta);
        else f = (1 - pow(1 - (s / smax) * (s / smax), (double)Dp)) / s;
        g[j] = s * f; direct += f * V[(size_t)j * N + a] * U[(size_t)j * N + b]; }
      if (f_ == 1) { C = 2; z1 = 2 * zeta; }
      if (f_ == 2) { eps = 0.04; C = 1 / (2 * sqrt(0.04)); }
      if (f_ == 3) { double e = 0, cc = 0;      /* measured eps and C of the polynomial */
        for (int q = 1; q <= 4000; q++) { double s = z1 + (smax - z1) * q / 4000.0; double v = 1 - pow(1 - (s / smax) * (s / smax), (double)Dp); if (fabs(v - 1) > e) e = fabs(v - 1); }
        for (int q = 1; q <= 2000; q++) { double s = z1 * q / 2000.0; double v = fabs((1 - pow(1 - (s / smax) * (s / smax), (double)Dp)) / s) * z1; if (v > cc) cc = v; }
        eps = e; C = cc; }
      /* measured (z1,eps,C) of this filter on the actual singular values */
      for (int j = 0; j < N; j++) { if (sig[j] >= z1) { if (fabs(g[j] - 1) > eps + 1e-12) { eps = fabs(g[j] - 1); } }
        else if (fabs(g[j]) * z1 / sig[j] > C + 1e-12) C = fabs(g[j]) * z1 / sig[j]; }
      double T1 = 0, T3 = 0, T4 = 0, SgY2 = 0;
      for (int j = 0; j < N; j++) {
        T1 += g[j] * ux[j] * uY[j]; SgY2 += g[j] * g[j] * uY[j] * uY[j];
        if (sig[j] >= z1) T3 += (g[j] - 1) * ux[j] * uw[j]; else T4 += (g[j] - 1) * ux[j] * uw[j]; }
      T1 *= c;
      double val = T1 + xw + T3 + T4;
      printf("   %-23s zeta=%-5g M^f = %+.3e (direct %+.3e)  [z1=%g eps=%.3f C=%.2f]\n", names[f_], zeta, val, direct, z1, eps, C);
      same("sum of the four terms = entry", val, direct);
      check("Claim 1: |S_g Y| vs (1+eps+C)/z1", sqrt(SgY2), (1 + eps + C) / z1);
      check("|c<x,S_g Y>| vs c|x|(1+eps+C)/z1", fabs(T1), c * xn * (1 + eps + C) / z1);
      check("large sigma: |T3| vs eps|x||w|", fabs(T3), eps * xn * wn);
      check("small sigma: |T4| vs (1+C) z1 |x||Nw|", fabs(T4), (1 + C) * z1 * xn * nwn);
      double bound = c * xn * (1 + eps + C) / z1 + th2 + eps * xn * wn + (1 + C) * z1 * xn * nwn;
      check("|M^f| vs bound of the proof", fabs(val), bound);
      if (m == r) check("eps and zeta terms vs 7eps + 10(1+C)z1", eps * xn * wn + (1 + C) * z1 * xn * nwn,
                        7 * eps + 10 * (1 + C) * z1);
      free(g);
    }
    free(w); free(Nw); free(ux); free(uw); free(uY); free(Bm); free(V); free(sig); free(Nn);
  }
  printf("   %s\n", fails ? "SOME CHECK FAILED" : "all identities and inequalities hold");
  return fails != 0;
}
