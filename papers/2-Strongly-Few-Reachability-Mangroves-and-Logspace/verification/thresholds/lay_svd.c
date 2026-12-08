/* Usage: cc -O2 -o lay_svd lay_svd.c -lm && ./lay_svd m r zeta [reversed: 0|1]
   Exact-SVD check of the barrier on the layered graph lay(G) of Apers-Edenhofer (Def. 3.2):
   vertices V x {0..n}; arcs (i,l)->(j,l+1) for (i,j) in E, l <= n-2; arcs (i,l)->(i,n), l <= n-1.
   G: s->t; w=x_0, m diamonds x_i->a_i,b_i->x_{i+1}; x_m->c_j->t (j<r).
   Reads entry ((s,0),(t,n)) of regularized inverses of L = I - A_lay; one-sided Jacobi SVD. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int m, r, nG, N;
static int idS, idT, idW;
static int vid(int v, int l) { return l * nG + v; }

int main(int argc, char **argv) {
  m = atoi(argv[1]); r = atoi(argv[2]); double zeta = atof(argv[3]); int rev = argc > 4 ? atoi(argv[4]) : 0;
  nG = 2 + (m + 1) + 2 * m + r;                   /* s, t, x_0..x_m, a_i, b_i, c_j */
  int *E = calloc(nG * nG, sizeof(int));
  idS = 0; idT = 1;
  int X = 2, Aa = X + m + 1, Bb = Aa + m, Cc = Bb + m; idW = X;
  E[idS * nG + idT] = 1;
  for (int i = 0; i < m; i++) {
    E[(X + i) * nG + Aa + i] = E[(X + i) * nG + Bb + i] = 1;
    E[(Aa + i) * nG + X + i + 1] = E[(Bb + i) * nG + X + i + 1] = 1;
  }
  for (int j = 0; j < r; j++) { E[(X + m) * nG + Cc + j] = 1; E[(Cc + j) * nG + idT] = 1; }
  if (rev) {   /* reverse G and exchange s and t: the backward-promise instance */
    int *F = calloc(nG * nG, sizeof(int));
    for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++) F[j * nG + i] = E[i * nG + j];
    free(E); E = F; int tmp = idS; idS = idT; idT = tmp;
  }
  int n = nG; N = nG * (n + 1);
  double *L = calloc((size_t)N * N, sizeof(double));      /* row-major L[a*N+b] */
  for (int a = 0; a < N; a++) L[(size_t)a * N + a] = 1.0;
  for (int l = 0; l <= n - 2; l++)
    for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++)
      if (E[i * nG + j]) L[(size_t)vid(i, l) * N + vid(j, l + 1)] -= 1.0;
  for (int l = 0; l <= n - 1; l++) for (int i = 0; i < nG; i++)
    L[(size_t)vid(i, l) * N + vid(i, n)] -= 1.0;
  /* columns of L as rows of B (B[j] = column j), V = identity */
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
  int a = vid(idS, 0), b = vid(idT, n);
  double inv = 0; for (int j = 0; j < N; j++) inv += V[(size_t)j * N + a] * B[(size_t)j * N + b] / sig[j];
  /* proof quantities: z = sum_{l<=h} (walk counts from (w,l)), h = n - 2m - 3 */
  int h = n - 2 * m - 3;
  double *z = calloc(N, sizeof(double));
  for (int l = 0; l <= h; l++) {           /* DP in layer order: all arcs go to higher layers */
    double *y = calloc(N, sizeof(double)); y[vid(idW, l)] = 1;
    for (int u = 0; u < N; u++) if (y[u] != 0) for (int v = 0; v < N; v++) if (u != v && L[(size_t)u * N + v] != 0) y[v] += y[u];
    for (int v = 0; v < N; v++) z[v] += y[v]; free(y);
  }
  double zn = 0; for (int v = 0; v < N; v++) zn += z[v] * z[v]; zn = sqrt(zn);
  double theta = sqrt(h + 1.0) / zn, ub = z[b] / zn, kappa = 1 - ub * ub;
  printf("%s m=%d r=%d |V(G)|=%d |V(lay G)|=%d sweeps=%d off=%.1e sigma_min=%.2e sigma_max=%.2f  Linv((s,0),(t,n))=%.6f  kappa=%.4f theta=%.1e\n",
         rev ? "reversed" : "forward ", m, r, nG, N, sweep, off, smin, smax, inv, kappa, theta);
  const char *names[4] = {"truncated SVD", "fuzzy threshold [z,2z)", "Tikhonov eps=0.04", "polynomial filter eps=0.05"};
  srand(1);
  double epsT = 0.04, epsP = 0.05; long D = (long)ceil(pow(smax / zeta, 2) * log(1 / epsP));
  for (int k = 0; k < 4; k++) {
    double val = 0, eps = 0, C = 0, z1 = zeta;
    for (int j = 0; j < N; j++) {
      double x = sig[j], f;
      if (k == 0) f = x >= zeta ? 1 / x : 0;
      else if (k == 1) f = x >= 2 * zeta ? 1 / x : (x >= zeta ? ((rand() & 1) ? 1 / x : 0) : 0);
      else if (k == 2) f = x / (x * x + epsT * zeta * zeta);
      else f = (1 - pow(1 - (x / smax) * (x / smax), (double)D)) / x;
      val += f * V[(size_t)j * N + a] * B[(size_t)j * N + b];
    }
    if (k == 1) { C = 2; z1 = 2 * zeta; }
    if (k == 2) { eps = epsT; C = 1 / (2 * sqrt(epsT)); }
    if (k == 3) { eps = epsP; C = sqrt(log(1 / epsP)) + 1; }
    double delta = theta / z1, eta = sqrt(kappa + 2 * delta);
    double bound = 2 * ((1 + eps) * eta + C * (delta + sqrt(kappa)));   /* Claims 1 and 2 */
    if (rev) printf("   %-28s L^f((s,0),(t,n)) = %+.4f   (part (c); its bound is checked by lay_back.c)\n", names[k], val);
    else printf("   %-28s L^f((s,0),(t,n)) = %+.4f   proof bound %.3f\n", names[k], val, bound);
  }
  return 0;
}
