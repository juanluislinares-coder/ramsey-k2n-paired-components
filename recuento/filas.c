// TK-2475. Row search in order 14. See README.md for arguments and scope.
// Set FILA to fix the initial row across all fractions of a single case.
// The extra test for unequal entries of A1 follows from U(A1)=0 and L1.
#include <stdint.h>
#if defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#else
typedef struct {
  int8_t a[16];
} int8x16_t;
static inline int8x16_t vld1q_s8(const int8_t *a) {
  int8x16_t r;
  for (int k = 0; k < 16; k++)
    r.a[k] = a[k];
  return r;
}
static inline int8x16_t vabdq_s8(int8x16_t a, int8x16_t b) {
  int8x16_t r;
  for (int k = 0; k < 16; k++) {
    int d = a.a[k] - b.a[k];
    r.a[k] = d < 0 ? -d : d;
  }
  return r;
}
static inline int vmaxvq_s8(int8x16_t a) {
  int m = 0;
  for (int k = 0; k < 16; k++)
    if (a.a[k] > m)
      m = a.a[k];
  return m;
}
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define PC __builtin_popcount
typedef struct {
  int8_t v[16];
  uint64_t c;
  uint16_t p, n;
  uint32_t q;
} V;
static V *base;
static int nb;
static int A[14][14], s1[14];
static V a_[14];
static V *R[14];
static int nR[14];
static V *bk[14][3][16];
static int nk[14][3][16];
static int modo, CZ, corta, hay, prim[14][14];
static long nod, sol;
static double fin;
static V fil[14];
static V *L1[14];
static int n1[14], listo[14];
static int ord_[14], der[14], rel[14],
    m_[14]; // paso t: fila ord_[t]; der: 1 = se deduce de la relación rel[t];
            // si no, rama con la relación rel[t] (o -1) y m_[t] vecinas sin
            // conocer contando ésta
#define TODO 9000000L
static int QM = 0, nP = 0, PE[400][14];
static int PM = 0, PT = 1; // PARTE=m/M: sólo las primeras filas con r%M==m
static FILE *LI;
static int LN;
static double seg(void) { return clock() / (double)CLOCKS_PER_SEC; }
static inline int dot(const V *a, const V *b) {
  return PC((a->p & b->p) | (a->n & b->n)) - PC((a->p & b->n) | (a->n & b->p));
}
static inline int qc(const V *a, int j) { return (a->c >> (4 * j)) & 15; }
static void pone(V *x) {
  x->p = x->n = 0;
  int z = 0;
  for (int j = 0; j < 14; j++) {
    if (x->v[j] == 1)
      x->p |= 1 << j;
    else if (x->v[j] == -1)
      x->n |= 1 << j;
    else
      z++;
  }
  x->q = z;
}
static void cod(V *x) {
  x->c = 0;
  for (int j = 0; j < 14; j++)
    x->c |= (uint64_t)(8 + dot(x, &a_[j])) << (4 * j);
}
static void plan(int i0) {
  int kn = 1 << i0, t = 1;
  ord_[0] = i0;
  der[0] = 0;
  rel[0] = -1;
  while (t < 14) {
    int mj = 99, bj = -1, br = -1;
    for (int r = 0; r < 14; r++)
      if (kn >> r & 1) {
        int f = 0, u = -1;
        for (int k = 0; k < 14; k++)
          if (A[r][k] && !(kn >> k & 1)) {
            f++;
            u = k;
          }
        if (f && f < mj) {
          mj = f;
          bj = u;
          br = r;
        }
      }
    if (bj < 0) {
      for (int j = 0; j < 14; j++)
        if (!(kn >> j & 1)) {
          bj = j;
          break;
        }
      mj = 9;
    }
    ord_[t] = bj;
    rel[t] = br;
    m_[t] = mj;
    der[t] = (mj == 1);
    kn |= 1 << bj;
    t++;
  }
}
static int
par(const V *x, int j, int t, int *pr,
    const int *pres) { // fila x en el lugar j frente a las t ya puestas (la
                       // primera ya se miró en fila1 salvo en las deducidas)
  int d[14], sm = 0;
  for (int i = t - 1; i >= 0; i--) {
    int o = ord_[i];
    const V *u = &fil[o];
    if (x->v[o] != u->v[j])
      return 0;
    if (qc(x, o) + qc(u, j) != 16)
      return 0;
    if (!modo) {
      d[i] = -dot(x, u);
      if (d[i] && s1[o] != s1[j])
        return 0;
      if (d[i] < 0 || d[i] > pres[o])
        return 0;
      sm += d[i];
    }
  }
  memcpy(pr, pres, 14 * sizeof(int));
  if (!modo) {
    pr[j] = 14 - (int)x->q - sm;
    if (pr[j] < 0)
      return 0;
    for (int i = 0; i < t; i++)
      pr[ord_[i]] -= d[i];
  }
  return 1;
}
static int m0;             // vecinas de la primera sin contar la propia
static void fila1(int j) { // lista de nivel 1 de la fila j frente a la primera
  int i0 = ord_[0];
  const V *u = &fil[i0];
  int e = u->v[j] + 1, qd = 16 - qc(u, j);
  n1[j] = 0;
  listo[j] = 1;
  if (qd > 15)
    return;
  int ve = A[i0][j] != 0 && m0 <= 4;
  int8_t T[16] = {0};
  if (ve)
    for (int l = 0; l < 14; l++)
      T[l] = (-(qc(u, l) - 8) - A[i0][i0] * u->v[l]) * A[i0][j];
  int8x16_t Tv = vld1q_s8(T);
  V *B = bk[j][e][qd];
  int c = nk[j][e][qd];
  V *o = L1[j];
  int m = 0;
  for (int r = 0; r < c; r++) {
    if (ve && vmaxvq_s8(vabdq_s8(Tv, vld1q_s8(B[r].v))) > m0 - 1)
      continue;
    if (!modo) {
      int d = dot(B + r, u);
      if (d && s1[i0] != s1[j])
        continue;
      if (d > 0 || -d > 14 - (int)u->q)
        continue;
    }
    o[m++] = B[r];
  }
  n1[j] = m;
}
static void dfs(int t, int *pres, int sq) {
  if (corta)
    return;
  if (t == 14) {
    if (!modo)
      for (int i = 0; i < 14; i++)
        if (pres[i])
          return;
    sol++;
    if (LI && fin > 1e8) {
      fprintf(LI, "%d ", LN);
      for (int i = 0; i < 14; i++)
        for (int j = 0; j < 14; j++)
          fputc("-0+"[fil[i].v[j] + 1], LI);
      fputc('\n', LI);
    }
    if (!hay) {
      hay = 1;
      for (int i = 0; i < 14; i++)
        for (int j = 0; j < 14; j++)
          prim[i][j] = fil[i].v[j];
    }
    return;
  }
  int j = ord_[t], r = rel[t];
  int8_t T[16] = {0};
  if (r >= 0) {
    int w[14];
    for (int l = 0; l < 14; l++)
      w[l] = -(qc(&fil[r], l) - 8);
    for (int i = 0; i < t; i++) {
      int k = ord_[i];
      if (A[r][k])
        for (int l = 0; l < 14; l++)
          w[l] -= A[r][k] * fil[k].v[l];
    }
    for (int l = 0; l < 14; l++)
      T[l] = w[l] * A[r][j];
  }
  int pr[14];
  if (der[t]) {
    V x;
    memset(&x, 0, sizeof x);
    int z = 0, zz = 0;
    for (int l = 0; l < 14; l++) {
      if (T[l] > 1 || T[l] < -1)
        return;
      x.v[l] = T[l];
      z += T[l];
      zz += T[l] * s1[l];
    }
    if (z || zz)
      return;
    pone(&x);
    if ((int)x.q < QM || sq + (int)x.q + (13 - t) * QM > CZ)
      return;
    cod(&x);
    if (qc(&x, j) != 8)
      return;
    if (!par(&x, j, t, pr, pres))
      return;
    nod++;
    fil[j] = x;
    dfs(t + 1, pr, sq + x.q);
    return;
  }
  if (!listo[j])
    fila1(j);
  int8x16_t Tv = vld1q_s8(T);
  int8_t lm = m_[t] - 1;
  int us = r >= 0 && lm < 4;
  const V *l = L1[j];
  int c = n1[j];
  for (int k = 0; k < c; k++) {
    const V *x = l + k;
    if (us) {
      if (vmaxvq_s8(vabdq_s8(Tv, vld1q_s8(x->v))) > lm)
        continue;
    }
    if ((int)x->q < QM || sq + (int)x->q + (13 - t) * QM > CZ)
      continue;
    if (!par(x, j, t, pr, pres))
      continue;
    if (!(++nod & 0xfff) && seg() > fin) {
      corta = 1;
      return;
    }
    fil[j] = *x;
    dfs(t + 1, pr, sq + x->q);
    if (corta)
      return;
  }
}
int main(int c_, char **v) {
  if (c_ < 6)
    return 2;
  int des = atoi(v[1]), paso = atoi(v[2]);
  double tope = atof(v[3]);
  modo = atoi(v[4]);
  CZ = atoi(v[5]);
  if (paso <= 0 || des < 0 || des >= paso || (getenv("SIM") && getenv("FILA")))
    return 2;
  if (getenv("PARTE") && !getenv("FILA") && !getenv("SIM"))
    return 2;
  if (getenv("SIM")) {
    FILE *q = fopen(getenv("SIM"), "r");
    if (!q)
      return 2;
    while (nP < 400 && fscanf(q, "%d", &PE[nP][0]) == 1) {
      for (int j = 1; j < 14; j++)
        if (fscanf(q, "%d", &PE[nP][j]) != 1)
          return 1;
      nP++;
    }
  }
  if (getenv("PARTE"))
    sscanf(getenv("PARTE"), "%d/%d", &PM, &PT);
  if (getenv("LISTA"))
    LI = fopen(getenv("LISTA"), "w");
  if (getenv("LISTA") && !LI)
    return 2;
  if (PT <= 0 || PM < 0 || PM >= PT)
    return 2;
  base = calloc(620000, sizeof(V));
  V *todo = malloc(TODO * sizeof(V));
  V *tm = malloc(700000 * sizeof(V));
  for (int p = 0; p < 16384; p++) {
    int r = 16383 & ~p;
    for (int n = r;; n = (n - 1) & r) {
      if (PC(p) == PC(n)) {
        V *x = &base[nb++];
        x->p = p;
        x->n = n;
        x->q = 14 - 2 * PC(p);
        for (int j = 0; j < 14; j++)
          x->v[j] = ((p >> j) & 1) - ((n >> j) & 1);
      }
      if (!n)
        break;
    }
  }
  for (int j = 0; j < 14; j++)
    L1[j] = malloc(620000 * sizeof(V));
  FILE *f = fopen("build/signos14.txt", "r");
  if (!f)
    return 2;
  int k, rep, ln = 0, us = 0;
  long tn = 0, ts = 0, cor = 0, he = 0;
  double t0 = seg(), mx = 0;
  while (fscanf(f, "%d %d", &k, &rep) == 2) {
    for (int i = 0; i < 196; i++)
      if (fscanf(f, "%d", &A[i / 14][i % 14]) != 1)
        return 1;
    int tr = 0, dg = 0;
    for (int i = 0; i < 14; i++) {
      tr += A[i][i];
      dg |= A[i][i] != 0;
    }
    LN = ln;
    if (ln++ % paso != des)
      continue;
    if (tr < 0)
      return 2;
    for (int k0 = 0; k0 < nP; k0++) {
      int used = 0;
      for (int i = 0; i < 14; i++) {
        int u = PE[k0][i];
        if (u < 0 || u >= 14 || (used & (1 << u)))
          return 3;
        used |= 1 << u;
      }
      for (int i = 0; i < 14; i++)
        for (int j = 0; j < 14; j++)
          if (A[PE[k0][i]][PE[k0][j]] != A[i][j])
            return 3;
    }
    double t = seg();
    for (int i = 0; i < 14; i++) {
      memset(&a_[i], 0, sizeof(V));
      s1[i] = 0;
      for (int j = 0; j < 14; j++) {
        a_[i].v[j] = A[i][j];
        s1[i] += A[i][j];
      }
      pone(&a_[i]);
    }
    // filas por lugar: suma 0 (ya), u.v=0, a_i.u=0 ; en cubetas por (entrada en
    // i0, cuarteto i0)
    int ngen = 0;
    for (int r = 0; r < nb; r++) {
      int z = 0;
      for (int j = 0; j < 14; j++)
        z += base[r].v[j] * s1[j];
      if (z)
        continue;
      tm[ngen] = base[r];
      cod(&tm[ngen]);
      ngen++;
    }
    int fix = getenv("FILA") ? atoi(getenv("FILA")) : -1;
    if (fix > 13 || (getenv("FILA") && fix < 0))
      return 2;
    int i0 = fix, yaS = 0;
    double mej = 1e9;
    for (int vuelta = fix >= 0 ? 14 : 0; vuelta < 15; vuelta++) {
      int ii = vuelta < 14 ? vuelta : i0;
      if (vuelta < 14 && dg && !A[ii][ii] && !nP)
        continue;
      if (nP && vuelta == 14)
        break;
      i0 = vuelta < 14 ? i0 : ii;
      int g = ii; // 14 ensayos cortos y la corrida de verdad
      plan(g);
      m0 = 0;
      for (int j = 0; j < 14; j++)
        if (j != g && A[g][j])
          m0++;
      nR[g] = 0;
      for (int r = 0; r < ngen; r++)
        nR[g] += qc(&tm[r], g) == 8;
      long pos = 0;
      for (int j = 0; j < 14; j++) {
        for (int e = 0; e < 3; e++)
          for (int q = 0; q < 16; q++)
            nk[j][e][q] = 0;
        for (int r = 0; r < ngen; r++)
          if (qc(&tm[r], j) == 8)
            nk[j][tm[r].v[g] + 1][qc(&tm[r], g)]++;
        for (int e = 0; e < 3; e++)
          for (int q = 0; q < 16; q++) {
            bk[j][e][q] = todo + pos;
            pos += nk[j][e][q];
            nk[j][e][q] = 0;
          }
        if (pos > TODO) {
          puts("memoria");
          return 1;
        }
        for (int r = 0; r < ngen; r++)
          if (qc(&tm[r], j) == 8) {
            int e = tm[r].v[g] + 1, q = qc(&tm[r], g);
            bk[j][e][q][nk[j][e][q]++] = tm[r];
          }
      }
      if (nP) {
        int rep = 1;
        for (int k = 0; k < nP; k++)
          if (PE[k][g] < g)
            rep = 0;
        if (vuelta == 14 || !rep)
          continue;
      }
      int salto = nP ? 1 : vuelta < 14 ? 499 : 1;
      double te = seg();
      fin = (vuelta < 14 && !nP) ? te + 0.5 : (LI || nP ? 1e9 : t + tope);
      if (!nP || !yaS) {
        nod = sol = 0;
        hay = 0;
      }
      yaS = 1;
      corta = 0;
      for (int r = 0; r < ngen && !corta; r += salto) {
        if ((vuelta == 14 || nP) && r % PT != PM)
          continue;
        if (nP) {
          if ((int)tm[r].q * 14 > CZ)
            continue;
          int me = 1;
          unsigned c0 = (unsigned)tm[r].p << 14 | tm[r].n;
          for (int k = 0; k < nP && me; k++)
            if (PE[k][g] == g) {
              unsigned a = 0, b = 0;
              for (int j = 0; j < 14; j++) {
                a |= ((tm[r].p >> j) & 1u) << PE[k][j];
                b |= ((tm[r].n >> j) & 1u) << PE[k][j];
              }
              if ((a << 14 | b) < c0)
                me = 0;
            }
          if (!me)
            continue;
          QM = tm[r].q;
        }
        if (qc(&tm[r], g) != 8 || (int)tm[r].q > CZ)
          continue;
        fil[g] = tm[r];
        memset(listo, 0, sizeof listo);
        int pr[14] = {0};
        pr[g] = 14 - tm[r].q;
        nod++;
        dfs(1, pr, tm[r].q);
      }
      if (vuelta < 14 && !nP) {
        te = seg() - te;
        if (corta)
          te = 1e8;
        if (te < mej || i0 < 0) {
          mej = te;
          i0 = g;
        }
      }
    }
    he++;
    tn += nod;
    ts += sol;
    cor += corta;
    t = seg() - t;
    if (t > mx)
      mx = t;
    if (sol || corta || c_ > 6) {
      printf(
          "línea %d A %d signo %d | filas %d | nodos %ld | U %ld%s | %.1f s\n",
          ln - 1, k, rep, nP ? 0 : nR[i0], nod, sol, corta ? " CORTADO" : "",
          t);
      if (hay && !modo) {
        for (int i = 0; i < 14; i++) {
          for (int j = 0; j < 14; j++)
            putchar("-0+"[prim[i][j] + 1]);
          putchar(' ');
        }
        puts("");
      }
      fflush(stdout);
    }
  }
  printf("parte %d/%d modo %d ceros<=%d: hechas %ld, cortadas %ld, nodos %ld, "
         "U en total %ld, %.0f s, la más larga %.1f s\n",
         des, paso, modo, CZ, he, cor, tn, ts, seg() - t0, mx);
  if (LI && fclose(LI))
    return 4;
  return (cor || !he) ? 5 : 0;
}
