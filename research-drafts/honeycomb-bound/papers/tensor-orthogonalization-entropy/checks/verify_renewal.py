#!/usr/bin/env python3
"""Checks for the renewal bound on the honeycomb entropy and for the bounds on I(A2^{(x)4})
(Sections 7.5 and 7.6 of the paper).  Python standard library only, exact integer arithmetic.
Logarithms are compared through a certified rational enclosure of log2 3.

  1. The sublattice A2(6) + A2(9) + <18>^4 of A2^{(x)3} and its index 72.
  2. An explicit orthogonal basis of a sublattice of A2^{(x)5} of index 2^34 3^12, the bound
     h(A2) <= (3 + 2 log2 3)/20 < 0.30850, and the recursion through m = 12.
  3. The inequalities behind I(A2^{(x)4}) >= 2^16, and an exhaustive check that no admissible
     list of norms has index below 2^16.

The renewal inequality (Proposition 7.9) and the norm gap for m = 4 are proved in the paper.
This script checks their numerical inputs and consequences.
"""
import itertools, math
from fractions import Fraction

# Exact rational enclosure of log2 3, certified by integer comparisons.
LO, HI = Fraction(1054, 665), Fraction(24727, 15601)
assert 2**LO.numerator < 3**LO.denominator and 3**HI.denominator < 2**HI.numerator
def log2_below(a, b, x):     # is a + b log2 3 < x ?   (b >= 0)
    return a + b*HI < x
def log2_above(a, b, x):     # is a + b log2 3 > x ?
    return a + b*LO > x

ok_all = True
def check(name, cond):
    global ok_all
    print(("PASS  " if cond else "FAIL  ") + name)
    ok_all &= bool(cond)

def kron(A, B):
    return [[a*b for a in ra for b in rb] for ra in A for rb in B]
A2 = [[2, 1], [1, 2]]
def A2pow(m):
    G = [[1]]
    for _ in range(m): G = kron(G, A2)
    return G
def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return 0
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c+1, n):
            f = M[r][c] / M[c][c]
            if f:
                for k in range(c, n): M[r][k] -= f*M[c][k]
    return int(d)
def bil(G, u, v):
    return sum(u[i]*G[i][j]*v[j] for i in range(len(u)) if u[i] for j in range(len(v)) if v[j])
def gram(G, vs): return [[bil(G, u, v) for v in vs] for u in vs]

# ---------------------------------------------------------------- 1. the k = 3 decomposition
# rho = multiplication by conj(zeta) on A2 = Z[zeta], e1 = 1, e2 = zeta:
#   rho(e1) = e1 - e2,  rho(e2) = e1.  On coefficient vectors, c -> Zm c.
Zm = [[1, 1], [-1, 0]]
check("rho preserves the A2 form", all(
    sum(Zm[a][i]*A2[a][b]*Zm[b][j] for a in range(2) for b in range(2)) == A2[i][j] for i in range(2) for j in range(2)))
def rho_on(c, f, k):
    out = [0]*(2**k)
    for idx, al in enumerate(itertools.product([0, 1], repeat=k)):
        if c[idx] == 0: continue
        for nb in (0, 1):
            co = Zm[nb][al[f]]
            if co:
                be = list(al); be[f] = nb
                out[int(''.join(map(str, be)), 2)] += co*c[idx]
    return out

G3 = A2pow(3)
v1 = [0, 0, 0, 0, -1, 0, 0, 1]          # norm 12
v2 = [0, 1, -1, 0, 1, -1, 0, 1]         # norm 18
W = [[-1, 0, 1, -1, 1, -1, 0, 1],
     [0, 0, 1, 0, 1, -1, -2, 1],
     [1, -2, -1, 1, 0, 1, 0, 0],
     [0, 0, 1, 0, 0, 1, 0, 0]]          # norms 18
check("rho v1 and rho v2 are the vectors printed in the paper",
      rho_on(v1, 0, 3) == [-1, 0, 0, 1, 0, 0, 0, 0] and rho_on(v2, 0, 3) == [1, 0, -1, 1, 0, -1, 1, 0])
blk1 = [v1, rho_on(v1, 0, 3)]
blk2 = [v2, rho_on(v2, 0, 3)]
gens3 = blk1 + blk2 + W
M3 = gram(G3, gens3)
target = [[0]*8 for _ in range(8)]
for i in range(2):
    for j in range(2):
        target[i][j] = 6*A2[i][j]; target[2+i][2+j] = 9*A2[i][j]
for i in range(4): target[4+i][4+i] = 18
check("Gram of (v1, rho v1, v2, rho v2, w1..w4) = 6 G + 9 G + 18 I_4, G the Gram matrix of A2", M3 == target)
check("|det| of the coefficient matrix = 72 = 2^3 3^2", abs(det(gens3)) == 72)
check("determinants: det(6 G) det(9 G) 18^4 = 72^2 det(A2^(x)3)",
      det(target) == 72**2 * det(G3) and det(G3) == 3**12)

# ---------------------------------------------------------------- 2. renewal recursion and A2^{(x)5}
# Proposition 7.9: if Lambda^{(x)k} contains an orthogonal sum of rescaled Lambda^{(x)j_i} (j_i < k) with index e, then
#   h(Lambda) <= log e / (k r^k - sum_i j_i r^{j_i}).
k, r, js, e = 3, 2, [1, 1, 0, 0, 0, 0], 72
check("rank count  sum r^{j_i} = r^k", sum(r**j for j in js) == r**k)
bound = math.log2(e) / (k*r**k - sum(j*r**j for j in js))
check("renewal denominator 3*2^3 - 2*(1*2) = 20 and 72 = 2^3 3^2", k*r**k - sum(j*r**j for j in js) == 20 and e == 2**3 * 3**2)
check("(3 + 2 log2 3)/20 < 0.30850", log2_below(3, 2, Fraction(3085, 10000)*20))
check("(15 + 4 log2 3)/64 < 0.33344", log2_below(15, 4, Fraction(33344, 100000)*64))
check("(2 - log2 3)/4 > 0.10375", 2 - HI > 4*Fraction(10375, 100000))
print("      h(A2) <= %.6f   (complete frame at m = 4: (15 + 4 log2 3)/64 = %.6f)" % (bound, (15 + 4*math.log2(3))/64))

# Explicit A2^{(x)5} witness from the decomposition tensored with A2^{(x)2}:
#   block (v, rho v) (x) A2^{(x)2}  ~=  rescaled A2^{(x)3}  -> orthogonalized by U3 (index 288),
#   w (x) A2^{(x)2}                 ~=  rescaled A2^{(x)2}  -> orthogonalized by U2 (index 8).
U2 = [[1, -1, -1, 0], [0, 2, 1, -1], [0, 2, 1, 1], [0, -4, 0, 0]]          # columns, Theorem 7.4
U3 = [[0, 1, 1, 1, -1, 0, -1, -1], [1, -1, 0, 0, 0, 0, 2, 2], [1, 0, -1, 0, 1, -1, 1, -1],
      [-1, 1, 1, -1, 0, 1, 0, -1], [1, 0, 0, -1, 1, 0, -1, 2], [-1, 1, -1, 1, 0, 1, 0, -1],
      [-1, -1, 1, 1, 0, 1, 0, -1], [0, 0, 0, 0, 0, -2, 0, 2]]               # columns, Theorem 7.5
def cols(U): return [[U[i][j] for i in range(len(U))] for j in range(len(U[0]))]
def tens(x, y): return [a*b for a in x for b in y]
G5 = A2pow(5)
basis2 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
witness5 = []
for blk in (blk1, blk2):
    for u in cols(U3):          # u indexed by (a, beta), a in {0,1} picks v or rho v, beta in {0,1}^2
        vec = [0]*32
        for a in range(2):
            for b in range(4):
                if u[a*4 + b]:
                    t = tens(blk[a], basis2[b])
                    vec = [x + u[a*4 + b]*y for x, y in zip(vec, t)]
        witness5.append(vec)
for w in W:
    for u in cols(U2):
        witness5.append(tens(w, u))
M5 = gram(G5, witness5)
diag5 = all(M5[i][j] == 0 for i in range(32) for j in range(32) if i != j)
check("A2^(x)5: the 32 assembled vectors are pairwise orthogonal", diag5)
D5 = abs(det(witness5))
check("A2^(x)5: |det| = 2^34 3^12 = 72^4 * 288^2 * 8^4", D5 == 2**34 * 3**12 == 72**4 * 288**2 * 8**4)
print("      norms:", sorted(M5[i][i] for i in range(32)))
print("      log2 I(A2^(x)5)/(5*32) <= %.6f" % (math.log2(D5)/160))
check("log2(2^34 3^12)/160 < 0.33138", log2_below(34, 12, Fraction(33138, 100000)*160))
check("this is below the m = 4 value: (2^34 3^12)^2 < (2^15 3^4)^5", D5**2 < (2**15 * 3**4)**5)
# Recursion I(m) <= 72^(2^t) I(1+t)^2 I(t)^4 for m = 3 + t, kept as exponents (a, b) of 2^a 3^b.
I = {0: (0, 0), 1: (1, 0), 2: (3, 0), 3: (5, 2), 4: (15, 4)}
for m in range(5, 13):
    t = m - 3
    I[m] = tuple(u*2**t + 2*x + 4*y for u, x, y in zip((3, 2), I[1 + t], I[t]))
check("recursion at m = 5 gives the explicit witness index", I[5] == (34, 12))
def at(m, x): return Fraction(x)*m*2**m
check("recursion: the bound at m = 6 is below 0.32479", log2_below(*I[6], at(6, "0.32479")))
check("recursion: the bound at m = 12 lies between 0.31720 and 0.31721",
      log2_above(*I[12], at(12, "0.31720")) and log2_below(*I[12], at(12, "0.31721")))

# ---------------------------------------------------------------- 3. lower bound I(A2^{(x)4}) >= 2^16
# (a) norm gap: for m >= 2 every non-minimal vector of A2^{(x)m} has norm >= 3*2^(m-1); for m = 4 the
#     norms are 16 or >= 24.  Proof by the binary identity |x(x)e1 + y(x)e2|^2 = q(x)+q(y)+q(x+y)
#     (checked in verify.py) and induction.  The base case is re-checked here by a box search.
G2 = A2pow(2)
norms2 = set()
for c in itertools.product(range(-3, 4), repeat=4):
    if any(c): norms2.add(bil(G2, c, c))
check("A2^(x)2: smallest norms are 4 then 6 (= 3*2^1)", sorted(norms2)[:2] == [4, 6])
# (b) per-norm inequality n (2/3)^{v3(n)} >= 16 for every admissible norm of A2^(x)4.
def v3(x):
    c = 0
    while x % 3 == 0: x //= 3; c += 1
    return c
adm = [n for n in range(2, 200000, 2) if n == 16 or n >= 24]
check("n (2/3)^{v3(n)} >= 16 for all even n in {16} u [24, 2*10^5)",
      all(Fraction(n)*Fraction(2, 3)**v3(n) >= 16 for n in adm))
# Since prod n = 3^32 Delta^2 and sum v3(n) = 32 + 2 v3(Delta):
#   2^64 = 16^16 <= prod n (2/3)^{v3 n} = 3^32 Delta^2 (2/3)^{32 + 2 v3(Delta)} = 2^32 Delta^2 (2/3)^{2 v3(Delta)},
#   so Delta >= Delta (2/3)^{v3(Delta)} >= 2^16.
check("algebra: 3^32 (2/3)^32 = 2^32", Fraction(3)**32 * Fraction(2, 3)**32 == 2**32)
# (c) exhaustive: no admissible norm multiset (even, 16 or >= 24, == 0 or 4 mod 6, at most one coprime
#     to 3, 3-adic majorization) for Delta = 256 k < 2^16.
wts = sorted(bin(a).count('1') for a in range(16)); Wj = [sum(wts[:j]) for j in range(17)]
def divisors(P):
    f = {}; x = P; p = 2
    while p*p <= x:
        while x % p == 0: f[p] = f.get(p, 0) + 1; x //= p
        p += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    ds = [1]
    for p, ee in f.items(): ds = [d*p**i for d in ds for i in range(ee+1)]
    return sorted(ds)
def ok_norm(n): return n % 2 == 0 and (n == 16 or n >= 24) and n % 6 in (0, 4)
def feasible(Delta):
    P = 3**32 * Delta * Delta
    ds = [d for d in divisors(P) if ok_norm(d)]
    def rec(rem, kk, lo, vals, cop):
        if kk == 16:
            if rem != 1: return False
            vs = sorted(vals); return all(sum(vs[:j]) >= Wj[j] for j in range(17))
        need = 16 - kk
        for i in range(lo, len(ds)):
            d = ds[i]
            if d**need > rem: break
            if rem % d: continue
            c = d % 3 != 0
            if cop and c: continue
            if rec(rem//d, kk+1, i, vals + [v3(d)], cop or c): return True
        return False
    return rec(P, 0, 0, [], False)
check("no admissible norm pattern for any Delta = 256k < 2^16", not any(feasible(256*kk) for kk in range(1, 256)))
check("Delta = 2^16 is arithmetically admissible (36^16)", feasible(2**16))
print("      2^16 = 65536 <= I(A2^(x)4) <= 2^15 3^4 = 2654208")

print()
print("ALL CHECKS PASSED" if ok_all else "SOME CHECKS FAILED")
raise SystemExit(0 if ok_all else 1)
