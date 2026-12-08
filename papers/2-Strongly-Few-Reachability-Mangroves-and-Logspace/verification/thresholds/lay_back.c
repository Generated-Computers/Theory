/* Usage: cc -O2 -o lay_back lay_back.c -lm && ./lay_back m r zeta tau
   Exact-SVD check of Proposition 7.10(c): the backward promise after the layering of
   Apers-Edenhofer.  G: s->t; w=x_0, m diamonds x_i->a_i,b_i->x_{i+1}; x_m->c_j->t (j<r).
   H = G^R with s and t exchanged (so N_H(v,t_H) <= 1).  lay(H) on V x {0..n}: arcs
   (i,l)->(j,l+1) for arcs i->j of H, l <= n-2, and (i,l)->(i,n), l <= n-1.
   L = I - A_lay(H); the entry read is L^f((s_H,0),(t_H,n)) = M^f((s,n),(t,0)) with M = L^T
   (vertex names of G from here on).  The proof writes x = row (s,n) of M^{-1}
   = e_(s,n) + sum_l e_(s,l) + sum_{mu<=n-2} e_(t,mu), phi = S_g e_(t,0), and
   M^f((s,n),(t,0)) = <x,phi>, and bounds four groups of terms:
     low t-layers   gamma <u_mu,phi>  <= (1+eps+C) delta_mu   and   <sum w'_mu,phi> <= sqrt(sum kappa_mu) |phi|,
     band t-layers  <sum e_(t,mu),phi> <= sqrt(#band) |phi|,
     high part q    |<q,phi>| <= eps |q| |P e_(t,0)| + (1+C) zeta |M^{-1} q|,
   with |phi| <= (1+eps)|P e_(t,0)| + C(delta_0 + sqrt(kappa_0)), |P e_(t,0)| <= sqrt(kappa_0 + 2 delta_0).
   A t-layer is low if delta_mu <= tau, otherwise high if zeta |col (t,mu) of M^{-1}| <= tau,
   otherwise band.  Every inequality is checked on the exact SVD; the partition is arbitrary
   for the identities, tau only decides which bound is used where. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int nG, N;
static int vid(int v, int l) { return l * nG + v; }
static int fails = 0;
static void check(const char *what, double lhs, double rhs) {
  int ok = lhs <= rhs + 1e-9;
  if (!ok) fails++;
  printf("      %-44s %.4e <= %.4e  %s\n", what, lhs, rhs, ok ? "ok" : "FAIL");
}

int main(int argc, char **argv) {
  int m = atoi(argv[1]), r = atoi(argv[2]); double zeta = atof(argv[3]), tau = atof(argv[4]);
  nG = 2 + (m + 1) + 2 * m + r;
  int sG = 0, tG = 1, X = 2, Aa = X + m + 1, Bb = Aa + m, Cc = Bb + m;
  int *E = calloc(nG * nG, sizeof(int));              /* arcs of G */
  E[sG * nG + tG] = 1;
  for (int i = 0; i < m; i++) {
    E[(X + i) * nG + Aa + i] = E[(X + i) * nG + Bb + i] = 1;
    E[(Aa + i) * nG + X + i + 1] = E[(Bb + i) * nG + X + i + 1] = 1;
  }
  for (int j = 0; j < r; j++) { E[(X + m) * nG + Cc + j] = 1; E[(Cc + j) * nG + tG] = 1; }
  int n = nG; N = nG * (n + 1);
  /* lay(H): arc i->j of H iff j->i of G */
  double *L = calloc((size_t)N * N, sizeof(double));
  for (int a = 0; a < N; a++) L[(size_t)a * N + a] = 1.0;
  for (int l = 0; l <= n - 2; l++)
    for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++)
      if (E[j * nG + i]) L[(size_t)vid(i, l) * N + vid(j, l + 1)] -= 1.0;
  for (int l = 0; l <= n - 1; l++) for (int i = 0; i < nG; i++) L[(size_t)vid(i, l) * N + vid(i, n)] -= 1.0;
  /* L^{-1} = walk counts of lay(H); vid order is topological (arcs go to higher vid) */
  double *Li = calloc((size_t)N * N, sizeof(double));
  for (int a = N - 1; a >= 0; a--) {
    Li[(size_t)a * N + a] = 1;
    for (int c = a + 1; c < N; c++) if (L[(size_t)a * N + c] != 0)
      for (int d = 0; d < N; d++) Li[(size_t)a * N + d] += Li[(size_t)c * N + d];
  }
  /* one-sided Jacobi SVD of L: L = sum sig_j u_j v_j^T, u_j = B[j], v_j = V[j] */
  double *B = malloc((size_t)N * N * sizeof(double)), *V = calloc((size_t)N * N, sizeof(double));
  for (int j = 0; j < N; j++) { for (int i = 0; i < N; i++) B[(size_t)j * N + i] = L[(size_t)i * N + j]; V[(size_t)j * N + j] = 1; }
  int sweep; double off = 1;
  for (sweep = 0; sweep < 100 && off > 1e-15; sweep++) {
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
  double *sig = malloc(N * sizeof(double)); double smax = 0, smin = 1e300;
  for (int j = 0; j < N; j++) { double a = 0; for (int i = 0; i < N; i++) a += B[(size_t)j * N + i] * B[(size_t)j * N + i];
    sig[j] = sqrt(a); for (int i = 0; i < N; i++) B[(size_t)j * N + i] /= sig[j]; if (sig[j] > smax) smax = sig[j]; if (sig[j] < smin) smin = sig[j]; }
  /* M = L^T = sum sig_j v_j u_j^T: left singular vectors of M are the v_j. */
  int as = vid(sG, n), bs = vid(tG, 0);        /* M^f(as,bs) = L^f(bs,as) */
  double inv = 0; for (int j = 0; j < N; j++) inv += V[(size_t)j * N + bs] * B[(size_t)j * N + as] / sig[j];
  /* x = row as of M^{-1} = column as of L^{-1}; check its form */
  double *x = malloc(N * sizeof(double)), *xf = calloc(N, sizeof(double));
  for (int v = 0; v < N; v++) x[v] = Li[(size_t)v * N + as];
  xf[vid(sG, n)] = 1; for (int l = 0; l <= n - 1; l++) xf[vid(sG, l)] = 1; for (int mu = 0; mu <= n - 2; mu++) xf[vid(tG, mu)] = 1;
  double xerr = 0; for (int v = 0; v < N; v++) xerr += fabs(x[v] - xf[v]);
  printf("m=%d r=%d n=|V(G)|=%d |V(lay H)|=%d sweeps=%d off=%.1e sigma_min=%.2e sigma_max=%.2f zeta=%g tau=%g\n",
         m, r, nG, N, sweep, off, smin, smax, zeta, tau);
  printf("   L^-1((s_H,0),(t_H,n)) = %.6f;  x = e_(s,n) + sum_l e_(s,l) + sum_mu e_(t,mu): error %.1e\n", inv, xerr);
  /* low rows: for t-layer mu, k = min(m, floor((n-1-mu)/2) - 1), row (x_{m-k}, mu+2k+2) of M^{-1}
     = column of L^{-1}; its (t,mu) entry is r 2^k. */
  int nl = n - 1;                                   /* t-layers mu = 0..n-2 */
  double **U = malloc(nl * sizeof(double *)); double *Rn = calloc(nl, sizeof(double)), *gam = calloc(nl, sizeof(double));
  double *cn = calloc(nl, sizeof(double)); int *kk = calloc(nl, sizeof(int));
  for (int mu = 0; mu < nl; mu++) {
    int k = (n - 1 - mu) / 2 - 1; if (k > m) k = m; kk[mu] = k; U[mu] = NULL;
    if (k >= 0) {
      int c = vid(X + m - k, mu + 2 * k + 2); U[mu] = malloc(N * sizeof(double)); double s2 = 0;
      for (int v = 0; v < N; v++) { U[mu][v] = Li[(size_t)v * N + c]; s2 += U[mu][v] * U[mu][v]; }
      Rn[mu] = sqrt(s2); for (int v = 0; v < N; v++) U[mu][v] /= Rn[mu]; gam[mu] = U[mu][vid(tG, mu)];
      if (fabs(Rn[mu] * gam[mu] - r * pow(2, k)) > 1e-6) printf("   unexpected walk count at mu=%d\n", mu);
    }
    double s2 = 0; for (int d = 0; d < N; d++) s2 += Li[(size_t)vid(tG, mu) * N + d] * Li[(size_t)vid(tG, mu) * N + d];
    cn[mu] = sqrt(s2);                               /* column (t,mu) of M^{-1} = row of L^{-1} */
  }
  /* disjointness of the supports of the low rows */
  int overlap = 0;
  for (int p = 0; p < nl; p++) for (int q = p + 1; q < nl; q++) if (U[p] && U[q])
    for (int v = 0; v < N; v++) if (U[p][v] != 0 && U[q][v] != 0) { overlap++; break; }
  printf("   pairs of low rows with overlapping supports: %d\n", overlap);
  const char *names[4] = {"truncated SVD", "fuzzy threshold [z,2z)", "Tikhonov eps=0.04", "polynomial eps=0.05"};
  srand(1);
  double epsT = 0.04, epsP = 0.05; long D = (long)ceil(pow(smax / zeta, 2) * log(1 / epsP));
  for (int f_ = 0; f_ < 4; f_++) {
    double eps = 0, C = 0, z1 = zeta; double *g = malloc(N * sizeof(double)), direct = 0;
    for (int j = 0; j < N; j++) {
      double s = sig[j], f;
      if (f_ == 0) f = s >= zeta ? 1 / s : 0;
      else if (f_ == 1) f = s >= 2 * zeta ? 1 / s : (s >= zeta ? ((rand() & 1) ? 1 / s : 0) : 0);
      else if (f_ == 2) f = s / (s * s + epsT * zeta * zeta);
      else f = (1 - pow(1 - (s / smax) * (s / smax), (double)D)) / s;
      g[j] = s * f; direct += f * V[(size_t)j * N + bs] * B[(size_t)j * N + as];
    }
    if (f_ == 1) { C = 2; z1 = 2 * zeta; }
    if (f_ == 2) { eps = epsT; C = 1 / (2 * sqrt(epsT)); }
    if (f_ == 3) { eps = epsP; C = sqrt(log(1 / epsP)) + 1; }
    if (f_ == 3) {   /* measured eps and C of the polynomial on the actual threshold */
      double e = 0, c = 0;
      for (int k = 1; k <= 4000; k++) { double s = z1 + (smax - z1) * k / 4000.0; double v = fabs(1 - pow(1 - (s / smax) * (s / smax), (double)D)); if (fabs(v - 1) > e) e = fabs(v - 1); }
      for (int k = 1; k <= 2000; k++) { double s = z1 * k / 2000.0; double v = fabs((1 - pow(1 - (s / smax) * (s / smax), (double)D)) / s) * z1; if (v > c) c = v; }
      eps = e > eps ? e : eps; C = c > C ? c : C;
    }
    /* phi = S_g e_bs = sum g_j v_j(bs) v_j;  P e_bs */
    double *phi = calloc(N, sizeof(double)), Pn2 = 0;
    for (int j = 0; j < N; j++) { double w = V[(size_t)j * N + bs];
      for (int v = 0; v < N; v++) phi[v] += g[j] * w * V[(size_t)j * N + v];
      if (sig[j] >= z1) Pn2 += w * w; }
    double val = 0, beta = 0; for (int v = 0; v < N; v++) { val += x[v] * phi[v]; beta += phi[v] * phi[v]; } beta = sqrt(beta);
    double Pn = sqrt(Pn2), kap0 = 1 - gam[0] * gam[0], del0 = 1 / (Rn[0] * z1);
    printf("   %-24s M^f((s,n),(t,0)) = %+.5f  (direct %+.5f)  eps=%.3f C=%.2f\n", names[f_], val, direct, eps, C);
    check("|P e_(t,0)| vs sqrt(kappa0+2 delta0)", Pn, sqrt(kap0 + 2 * del0));
    check("|phi| vs (1+eps)|P e| + C(delta0+sqrt kappa0)", beta, (1 + eps) * Pn + C * (del0 + sqrt(kap0)));
    /* partition of the t-layers */
    double t1 = 0, b1 = 0, t3 = 0, sk = 0; int nlow = 0, nband = 0, nhigh = 0;
    double *wsum = calloc(N, sizeof(double)), *q = calloc(N, sizeof(double)), *rest = calloc(N, sizeof(double));
    char cls[512]; int cl = 0;
    q[vid(sG, n)] = 1; for (int l = 0; l <= n - 1; l++) q[vid(sG, l)] = 1;
    for (int mu = 0; mu < nl; mu++) {
      double dl = U[mu] ? 1 / (z1 * Rn[mu]) : 1e300;
      if (dl <= tau) {
        nlow++; cls[cl++] = 'L';
        double ip = 0; for (int v = 0; v < N; v++) ip += U[mu][v] * phi[v];
        t1 += gam[mu] * ip; b1 += (1 + eps + C) * dl;
        check("  low: |<u_mu,phi>| vs (1+eps+C) delta_mu", fabs(ip), (1 + eps + C) * dl);
        for (int v = 0; v < N; v++) wsum[v] -= gam[mu] * U[mu][v];
        wsum[vid(tG, mu)] += 1; sk += 1 - gam[mu] * gam[mu];
      } else if (z1 * cn[mu] <= tau) {
        nhigh++; cls[cl++] = 'H'; q[vid(tG, mu)] = 1;
      } else {
        nband++; cls[cl++] = 'B'; t3 += phi[vid(tG, mu)];
      }
    }
    cls[cl] = 0;
    double t2 = 0, wn = 0; for (int v = 0; v < N; v++) { t2 += wsum[v] * phi[v]; wn += wsum[v] * wsum[v]; }
    double t4 = 0, qn = 0; for (int v = 0; v < N; v++) { t4 += q[v] * phi[v]; qn += q[v] * q[v]; } qn = sqrt(qn);
    double *zq = calloc(N, sizeof(double)), zn = 0;   /* z = M^{-1} q = L^{-T} q */
    for (int c = 0; c < N; c++) if (q[c] != 0) for (int d = 0; d < N; d++) zq[d] += q[c] * Li[(size_t)c * N + d];
    for (int d = 0; d < N; d++) zn += zq[d] * zq[d]; zn = sqrt(zn);
    printf("      t-layers 0..%d: %s  (low %d, band %d, high %d)\n", nl - 1, cls, nlow, nband, nhigh);
    printf("      |sum w'_mu| = %.4f = sqrt(sum kappa_mu) = %.4f\n", sqrt(wn), sqrt(sk));
    check("  low rows: |sum gamma<u,phi>| vs sum (1+eps+C)delta", fabs(t1), b1);
    check("  low rest: |<sum w',phi>| vs sqrt(sum kappa)|phi|", fabs(t2), sqrt(sk) * beta);
    check("  band: |sum phi_(t,mu)| vs sqrt(#band)|phi|", fabs(t3), sqrt((double)nband) * beta);
    check("  high: |<q,phi>| vs eps|q||Pe| + (1+C)zeta|M^-1 q|", fabs(t4), eps * qn * Pn + (1 + C) * z1 * zn);
    printf("      pieces: low rows %+.5f, low rest %+.5f, band %+.5f, high %+.5f; sum %+.5f vs value %+.5f\n",
           t1, t2, t3, t4, t1 + t2 + t3 + t4, val);
    double total = b1 + sqrt(sk) * beta + sqrt((double)nband) * beta + eps * qn * Pn + (1 + C) * z1 * zn;
    printf("      bound of the proof for these numbers: %.4f  (|q|=%.2f, |M^-1 q|=%.2f, |phi|=%.4f)\n", total, qn, zn, beta);
    free(phi); free(wsum); free(q); free(rest); free(zq); free(g);
  }
  printf("   %s\n", fails ? "SOME CHECK FAILED" : "all inequalities hold");
  return fails != 0;
}
