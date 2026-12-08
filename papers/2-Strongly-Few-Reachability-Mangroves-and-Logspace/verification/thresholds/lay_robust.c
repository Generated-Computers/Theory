/* Usage: cc -O2 -o lay_robust lay_robust.c -lm && ./lay_robust m r
   The graphs G1 and G0 of Proposition 7.11 after the layering of Apers-Edenhofer (Def. 3.2):
   vertices V x {0..n}; arcs (i,l)->(j,l+1) for (i,j) in E, l <= n-2; arcs (i,l)->(i,n), l <= n-1.
   G1: w = x_0, m diamonds x_i -> a_i, b_i -> x_{i+1}; x_m -> c_j -> t (j < r); x_m -> z;
       x_m -> q_l (l < r-3); s -> c_0, s -> z.   G0: the same without the two arcs at s.
   Prints the entry ((s,0),(t,n)) of the truncated inverse of L = I - A_lay for several thresholds
   (one-sided Jacobi SVD).  Proposition 7.11 is about I - A_G; this program shows that its
   cancellation does not survive the layering: the layered entry of G1 is of order 1/n and
   depends on zeta, while G0 gives 0. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int nG, N;
static int vid(int v, int l) { return l * nG + v; }
int main(int argc, char **argv) {
  int m = atoi(argv[1]), r = atoi(argv[2]);
  nG = 3 + (m + 1) + 2 * m + r + (r - 3);          /* s,t,z,x,a,b,c,q */
  int S = 0, T = 1, Z = 2, X = 3, Aa = X + m + 1, Bb = Aa + m, Cc = Bb + m, Q = Cc + r;
  int *E = calloc(nG * nG, sizeof(int));
  for (int i = 0; i < m; i++) { E[(X+i)*nG+Aa+i] = E[(X+i)*nG+Bb+i] = 1; E[(Aa+i)*nG+X+i+1] = E[(Bb+i)*nG+X+i+1] = 1; }
  for (int j = 0; j < r; j++) { E[(X+m)*nG+Cc+j] = 1; E[(Cc+j)*nG+T] = 1; }
  E[(X+m)*nG+Z] = 1; for (int l = 0; l < r - 3; l++) E[(X+m)*nG+Q+l] = 1;
  for (int yes = 1; yes >= 0; yes--) {
    E[S*nG+Cc] = E[S*nG+Z] = yes;
    int n = nG; N = nG * (n + 1);
    double *L = calloc((size_t)N * N, sizeof(double));
    for (int a = 0; a < N; a++) L[(size_t)a*N+a] = 1.0;
    for (int l = 0; l <= n - 2; l++) for (int i = 0; i < nG; i++) for (int j = 0; j < nG; j++)
      if (E[i*nG+j]) L[(size_t)vid(i,l)*N+vid(j,l+1)] -= 1.0;
    for (int l = 0; l <= n - 1; l++) for (int i = 0; i < nG; i++) L[(size_t)vid(i,l)*N+vid(i,n)] -= 1.0;
    double *B = malloc((size_t)N*N*sizeof(double)), *V = calloc((size_t)N*N, sizeof(double));
    for (int j = 0; j < N; j++) { for (int i = 0; i < N; i++) B[(size_t)j*N+i] = L[(size_t)i*N+j]; V[(size_t)j*N+j] = 1; }
    int sweep; double off = 1;
    for (sweep = 0; sweep < 100 && off > 1e-15; sweep++) { off = 0;
      for (int p = 0; p < N-1; p++) for (int q = p+1; q < N; q++) {
        double *bp = B+(size_t)p*N, *bq = B+(size_t)q*N, al = 0, be = 0, ga = 0;
        for (int i = 0; i < N; i++) { al += bp[i]*bp[i]; be += bq[i]*bq[i]; ga += bp[i]*bq[i]; }
        if (al == 0 || be == 0 || fabs(ga) <= 1e-16*sqrt(al*be)) continue;
        double o = fabs(ga)/sqrt(al*be); if (o > off) off = o;
        double z = (be-al)/(2*ga), t = (z >= 0 ? 1.0 : -1.0)/(fabs(z)+sqrt(1+z*z)), c = 1/sqrt(1+t*t), s = c*t;
        for (int i = 0; i < N; i++) { double x = bp[i], y = bq[i]; bp[i] = c*x-s*y; bq[i] = s*x+c*y; }
        double *vp = V+(size_t)p*N, *vq = V+(size_t)q*N;
        for (int i = 0; i < N; i++) { double x = vp[i], y = vq[i]; vp[i] = c*x-s*y; vq[i] = s*x+c*y; } } }
    double *sig = malloc(N*sizeof(double));
    for (int j = 0; j < N; j++) { double a = 0; for (int i = 0; i < N; i++) a += B[(size_t)j*N+i]*B[(size_t)j*N+i];
      sig[j] = sqrt(a); for (int i = 0; i < N; i++) B[(size_t)j*N+i] /= sig[j]; }
    int a = vid(S, 0), b = vid(T, n);
    printf("%s m=%d r=%d |V(G)|=%d |V(lay)|=%d sweeps=%d\n", yes ? "yes" : "no ", m, r, nG, N, sweep);
    double zs[] = {1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4};
    for (int k = 0; k < 7; k++) { double val = 0; int cnt = 0;
      for (int j = 0; j < N; j++) if (sig[j] >= zs[k]) val += V[(size_t)j*N+a]*B[(size_t)j*N+b]/sig[j]; else cnt++;
      printf("   zeta=%.0e dropped=%3d  truncated entry %+.6f\n", zs[k], cnt, val); }
    free(L); free(B); free(V); free(sig);
  }
  return 0;
}
