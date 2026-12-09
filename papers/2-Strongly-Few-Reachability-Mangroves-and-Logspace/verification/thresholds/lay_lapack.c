/* Usage: cc -O2 -o lay_lapack lay_lapack.c -llapack -lm      (macOS: -framework Accelerate)
          ./lay_lapack mode m r L
   Larger layered instances with the LAPACK SVD (dgesdd), for the discussion after
   Proposition 7.12 and for Problem 36.4.  Prints the truncated and the Tikhonov (eps = 0.04)
   estimates for thresholds 3e-2 down to 1e-6, for the yes-instance and the no-instance.
   G: s,t,z; chain x_0..x_m with diamonds x_i->a_i,b_i->x_{i+1}; x_m->c_j->t (j<r);
      x_m->q_l (l<r-3); x_m->z; and s->p_1->...->p_L->{c_0,z} (for L=0: s->c_0, s->z).
      The no-instance drops the first arc at s.  With L=0 and m=r this is G1/G0 of
      Proposition 7.11; with L=2m the walks from (s,0) reach c_0 and z at layer 2m+1, in the
      copy of the gadget that starts at (x_0,0).
   mode F: forward promise, L = I - A_lay(G), entry ((s,0),(t,n)).
   mode B: backward promise, M = I - A_R with R the arcs (i,l+1)->(j,l) for arcs i->j of G,
           l<=n-2, and (i,n)->(i,l), l<=n-1; entry ((s,n),(t,0)), which is the entry
           ((s,0),(t,n)) of I - A_lay(H) for H = G^R with s and t exchanged. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
extern void dgesdd_(char *, int *, int *, double *, int *, double *, double *, int *, double *, int *,
                    double *, int *, int *, int *);
static int nG, N;
static int vid(int v, int l) { return l * nG + v; }
int main(int argc, char **argv) {
  char mode = argv[1][0]; int m = atoi(argv[2]), r = atoi(argv[3]), Lp = atoi(argv[4]);
  nG = 3 + (m + 1) + 2 * m + r + (r - 3) + Lp;
  int S = 0, T = 1, Z = 2, X = 3, Aa = X + m + 1, Bb = Aa + m, Cc = Bb + m, Q = Cc + r, Pp = Q + (r - 3);
  int n = nG; N = nG * (n + 1);
  for (int yes = 1; yes >= 0; yes--) {
    int *E = calloc(nG * nG, sizeof(int));
    for (int i = 0; i < m; i++) { E[(X+i)*nG+Aa+i] = E[(X+i)*nG+Bb+i] = 1; E[(Aa+i)*nG+X+i+1] = E[(Bb+i)*nG+X+i+1] = 1; }
    for (int j = 0; j < r; j++) { E[(X+m)*nG+Cc+j] = 1; E[(Cc+j)*nG+T] = 1; }
    E[(X+m)*nG+Z] = 1; for (int l = 0; l < r - 3; l++) E[(X+m)*nG+Q+l] = 1;
    if (Lp == 0) { E[S*nG+Cc] = E[S*nG+Z] = yes; }
    else { E[S*nG+Pp] = yes; for (int i = 1; i < Lp; i++) E[(Pp+i-1)*nG+Pp+i] = 1; E[(Pp+Lp-1)*nG+Cc] = E[(Pp+Lp-1)*nG+Z] = 1; }
    double *A = calloc((size_t)N * N, sizeof(double));          /* column-major */
    #define EL(i, j) A[(size_t)(i) + (size_t)(j) * N]
    for (int p = 0; p < N; p++) EL(p, p) = 1;
    int ra, rb;
    if (mode == 'F') {
      for (int l = 0; l <= n - 2; l++) for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++)
        if (E[i*nG+j]) EL(vid(i, l), vid(j, l + 1)) -= 1;
      for (int l = 0; l <= n - 1; l++) for (int i = 0; i < nG; i++) EL(vid(i, l), vid(i, n)) -= 1;
      ra = vid(S, 0); rb = vid(T, n);
    } else {
      for (int l = 0; l <= n - 2; l++) for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++)
        if (E[i*nG+j]) EL(vid(i, l + 1), vid(j, l)) -= 1;
      for (int l = 0; l <= n - 1; l++) for (int i = 0; i < nG; i++) EL(vid(i, n), vid(i, l)) -= 1;
      ra = vid(S, n); rb = vid(T, 0);
    }
    double *s = malloc(N * sizeof(double)), *U = malloc((size_t)N * N * sizeof(double)), *VT = malloc((size_t)N * N * sizeof(double));
    int *iw = malloc(8 * N * sizeof(int)), info, lw = -1; double wq; char jz = 'A';
    dgesdd_(&jz, &N, &N, A, &N, s, U, &N, VT, &N, &wq, &lw, iw, &info);
    lw = (int)wq; double *wk = malloc((size_t)lw * sizeof(double));
    dgesdd_(&jz, &N, &N, A, &N, s, U, &N, VT, &N, wk, &lw, iw, &info);
    if (info) { printf("dgesdd info %d\n", info); return 1; }
    /* L^f(a,b) = sum_j f(s_j) V[a,j] U[b,j], with V[a,j] = VT[j + a N] */
    double inv = 0; for (int j = 0; j < N; j++) inv += VT[(size_t)j + (size_t)ra * N] * U[(size_t)rb + (size_t)j * N] / s[j];
    printf("%s %s m=%d r=%d L=%d |V(G)|=%d |V(lay)|=%d  sigma_min=%.3e  inverse entry %.6f\n", mode == 'F' ? "forward " : "backward",
           yes ? "yes" : "no ", m, r, Lp, nG, N, s[N - 1], inv);
    double zs[] = {3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6};
    for (int k = 0; k < 10; k++) { double tr = 0, tk = 0; int cnt = 0;
      for (int j = 0; j < N; j++) { double w = VT[(size_t)j + (size_t)ra * N] * U[(size_t)rb + (size_t)j * N];
        if (s[j] >= zs[k]) tr += w / s[j]; else cnt++;
        tk += w * s[j] / (s[j] * s[j] + 0.04 * zs[k] * zs[k]); }
      printf("   zeta=%.0e dropped=%4d  truncated %+.3e  Tikhonov %+.3e\n", zs[k], cnt, tr, tk); }
    free(E); free(A); free(s); free(U); free(VT); free(iw); free(wk);
  }
  return 0;
}
