#!/usr/bin/env python3
"""Exact checks for every explicit certificate in
"Tensor Orthogonalization Entropy of Euclidean Lattices".

Standard library only; all arithmetic is exact (Python integers and Fractions).
Run:  python3 verify.py      (exit status 0 iff every check passes)
"""
import itertools
import math
from fractions import Fraction

FAILS = []


def check(name, cond):
    print(("PASS  " if cond else "FAIL  ") + name)
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- linear algebra
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def det(M):
    """Exact determinant (Gaussian elimination over Q)."""
    A = [[Fraction(x) for x in r] for r in M]
    n, s = len(A), 1
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            s = -s
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c, n):
                A[r][k] -= f * A[c][k]
    out = Fraction(s)
    for i in range(n):
        out *= A[i][i]
    assert out.denominator == 1
    return int(out)


def is_diag(M):
    return all(M[i][j] == 0 for i in range(len(M)) for j in range(len(M)) if i != j)


def diag_of(M):
    return [M[i][i] for i in range(len(M))]


def gram_change(U, G):
    return matmul(matmul(transpose(U), G), U)


def block_diag(*Bs):
    n = sum(len(B) for B in Bs)
    M = [[0] * n for _ in range(n)]
    o = 0
    for B in Bs:
        for i in range(len(B)):
            for j in range(len(B)):
                M[o + i][o + j] = B[i][j]
        o += len(B)
    return M


# ---------------------------------------------------------------- A2 tensor powers
A2 = [[2, 1], [1, 2]]
IDX = {m: list(itertools.product([0, 1], repeat=m)) for m in range(1, 6)}


def A2pow(m):
    I = IDX[m]
    return [[math.prod(A2[a[k]][b[k]] for k in range(m)) for b in I] for a in I]


for m in range(1, 5):
    check(f"det(A2^(x){m}) = 3^({m}*2^{m-1})", det(A2pow(m)) == 3 ** (m * 2 ** (m - 1)))

# Eisenstein integers a + b*z, z = exp(i*pi/3), z^2 = z - 1, conj(z) = 1 - z.
def emul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def econj(x):
    a, b = x
    return (a + b, -b)


def phi_matrix(m):
    """Columns: Phi_m(e_alpha) in Z[z]^(2^(m-1)) written in the basis (1, z) per slot."""
    cols = []
    for al in IDX[m]:
        v = []
        for eps in itertools.product([0, 1], repeat=m - 1):
            x = (0, 1) if al[0] else (1, 0)
            for j in range(1, m):
                f = (0, 1) if al[j] else (1, 0)
                if eps[j - 1]:
                    f = econj(f)
                x = emul(x, f)
            v += list(x)
        cols.append(v)
    return transpose(cols)


for m in (2, 3, 4):
    P = phi_matrix(m)
    big = block_diag(*([A2] * 2 ** (m - 1)))
    check(f"Phi_{m} is an isometry A2^(x){m} -> A2^(+){2**(m-1)}", gram_change(P, big) == A2pow(m))
    check(f"[A2^(+){2**(m-1)} : Phi_{m}(A2^(x){m})] = 3^{(m-1)*2**(m-2)}",
          abs(det(P)) == 3 ** ((m - 1) * 2 ** (m - 2)))

# Q^T diag(2,6) Q = 4 A2  (3-adic diagonalizer)
Q = [[2, 1], [0, 1]]
check("Q^T diag(2,6) Q = 4*A2", gram_change(Q, [[2, 0], [0, 6]]) == [[8, 4], [4, 8]])

# Witness for A2^(x)2 (columns are basis vectors; rows indexed by (a1,a2) lexicographically)
U2 = [[1, -1, -1, 0],
      [0, 2, 1, -1],
      [0, 2, 1, 1],
      [0, -4, 0, 0]]
D2 = gram_change(U2, A2pow(2))
check("U2 orthogonalizes A2^(x)2 with norms (4,36,6,6)", is_diag(D2) and diag_of(D2) == [4, 36, 6, 6])
check("|det U2| = 8", abs(det(U2)) == 8)

U3 = [[0, 1, 1, 1, -1, 0, -1, -1],
      [1, -1, 0, 0, 0, 0, 2, 2],
      [1, 0, -1, 0, 1, -1, 1, -1],
      [-1, 1, 1, -1, 0, 1, 0, -1],
      [1, 0, 0, -1, 1, 0, -1, 2],
      [-1, 1, -1, 1, 0, 1, 0, -1],
      [-1, -1, 1, 1, 0, 1, 0, -1],
      [0, 0, 0, 0, 0, -2, 0, 2]]
D3 = gram_change(U3, A2pow(3))
check("U3 orthogonalizes A2^(x)3 with norms (18,18,18,18,12,18,36,54)",
      is_diag(D3) and diag_of(D3) == [18, 18, 18, 18, 12, 18, 36, 54])
check("|det U3| = 288", abs(det(U3)) == 288)

U4 = [
    [0, -1, 0, 0, -1, 0, 1, 1, -1, -1, -1, 0, -1, 0, 0, 1],
    [-1, 1, 0, 0, 1, 1, 0, -2, 0, 0, 1, -1, 1, -1, 1, -1],
    [1, 1, 0, 0, 1, 1, 0, -2, 0, 1, 0, -1, 1, 1, -1, -1],
    [0, 0, 0, 0, -2, -2, 0, 4, 1, -1, -1, 1, 0, 0, 0, 0],
    [0, 1, 1, 0, 1, -1, 0, -2, 0, 1, 1, 1, 0, -1, -1, -1],
    [1, -1, -1, 1, 0, 0, 0, 4, 1, -1, 0, 0, -1, 1, 0, 0],
    [-1, -1, -1, -1, 0, 0, 0, 4, 1, 0, -1, 0, -1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, -8, -1, 1, 1, -1, 1, -1, -1, 1],
    [0, 1, -1, 0, 1, -1, 0, -2, 0, 1, 1, 1, 1, 1, 1, 0],
    [1, -1, 1, -1, 0, 0, 0, 4, 1, -1, 0, 0, 0, 0, -1, 1],
    [-1, -1, 1, 1, 0, 0, 0, 4, 1, 0, -1, 0, 0, -1, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, -8, -1, 1, 1, -1, -1, 1, 1, -1],
    [0, 0, 0, 0, -2, 2, 0, 4, 1, 0, 0, -1, -1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, -8, -1, 1, -1, 1, 1, -1, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, -8, -1, -1, 1, 1, 1, 1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],
]
D4 = gram_change(U4, A2pow(4))
check("U4 orthogonalizes A2^(x)4 with norms (36^4,72^2,16,1296,54^8)",
      is_diag(D4) and diag_of(D4) == [36] * 4 + [72] * 2 + [16, 1296] + [54] * 8)
check("|det U4| = 2^15 * 3^4", abs(det(U4)) == 2 ** 15 * 3 ** 4)
check("A2 window endpoints",
      abs((2 - math.log2(3)) / 4 - 0.10376) < 1e-5 and abs((15 + 4 * math.log2(3)) / 64 - 0.33344) < 1e-5)


# A2^(x)2: at most two mutually orthogonal vectors of norm 6 (exhaustive over the
# finite set of norm-6 vectors, enumerated through the isometry Phi_2 is avoided:
# we enumerate directly in a box that provably contains them; |coords| <= 3 suffices
# because the Gram matrix has smallest eigenvalue 1, so |x_i|^2 <= norm = 6).
G2 = A2pow(2)
def qf(G, v):
    return sum(v[i] * G[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))
def bil(G, u, v):
    return sum(u[i] * G[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))
# A2 - I = [[1,1],[1,1]] is positive semidefinite, so A2 (x) A2 - I (x) I
# = (A2 - I) (x) A2 + I (x) (A2 - I) is too: every coordinate obeys x_i^2 <= norm.
# Hence all vectors of norm <= 6 lie in the box |x_i| <= 2.
six = [v for v in itertools.product(range(-2, 3), repeat=4) if qf(G2, v) == 6]
best = 0
for a in six:
    for b in six:
        if bil(G2, a, b) == 0:
            best = max(best, 2)
            for c in six:
                if bil(G2, a, c) == 0 and bil(G2, b, c) == 0:
                    best = 3
check("A2^(x)2: no three mutually orthogonal norm-6 vectors", len(six) > 0 and best == 2)
check("A2^(x)2: minimum norm 4 (box search, |x_i| <= 2)",
      min(qf(G2, v) for v in itertools.product(range(-2, 3), repeat=4) if any(v)) == 4)


# --------------------------------------------------- arithmetic exclusion for A2^(x)3
W3 = sorted(sum(a) for a in IDX[3])          # Hamming weights 0,1,1,1,2,2,2,3
WMIN = [sum(W3[:j]) for j in range(9)]       # w_j


def feasible_norm_multisets(Delta):
    """Sorted 8-tuples of even integers >= 8 with product 3^12*Delta^2 obeying the 3-adic
    majorization (any j of them have 3-valuation sum >= w_j)."""
    target = 3 ** 12 * Delta ** 2
    sols = []

    def v3(x):
        c = 0
        while x % 3 == 0:
            x //= 3
            c += 1
        return c

    def rec(rem, k, lo, acc):
        if k == 1:
            if rem >= lo and rem % 2 == 0:
                cand = acc + [rem]
                vs = sorted(v3(x) for x in cand)
                if all(sum(vs[:j]) >= WMIN[j] for j in range(1, 9)):
                    sols.append(tuple(cand))
            return
        d = lo
        while d ** k <= rem:
            if rem % d == 0 and d % 2 == 0:
                rec(rem // d, k - 1, d, acc + [d])
            d += 1

    rec(target, 8, 8, [])
    return sols


for Delta in (16, 32, 48):
    check(f"A2^(x)3: no admissible norm multiset at index {Delta}", feasible_norm_multisets(Delta) == [])
sols64 = feasible_norm_multisets(64)
check("A2^(x)3: admissible norm multisets exist at index 64 (arithmetic alone stops at 64)", len(sols64) > 0)
print("      index-64 admissible multisets:", sols64)


# --------------------------------------------------- exhaustive search: I(A2^(x)3) = 288
G3 = A2pow(3)
N8 = 8


def enum_vectors(G, B):
    """All nonzero x in Z^n with x^T G x <= B (exact Fincke-Pohst with rational
    completion of squares: q(x) = sum_i D_i (x_i + sum_{j>i} m_ij x_j)^2)."""
    n = len(G)
    A = [[Fraction(G[i][j]) for j in range(n)] for i in range(n)]
    D = [None] * n
    m = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        D[i] = A[i][i]
        for j in range(i + 1, n):
            m[i][j] = A[i][j] / A[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                A[j][k] -= A[j][i] * A[i][k] / A[i][i]
    out, x = [], [0] * n

    def rec(i, rem):
        c = -sum(m[i][j] * x[j] for j in range(i + 1, n))
        r = math.sqrt(float(rem / D[i]))
        for xi in range(math.ceil(c - r - 1), math.floor(c + r + 1) + 1):
            t = D[i] * (xi - c) ** 2
            if t > rem:
                continue
            x[i] = xi
            if i == 0:
                if any(x):
                    out.append(tuple(x))
            else:
                rec(i - 1, rem - t)
        x[i] = 0

    rec(n - 1, Fraction(B))
    return out


def canon(v):
    for a in v:
        if a:
            return v if a > 0 else tuple(-b for b in v)
    return v


def matvec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


allv = enum_vectors(G3, 72)
bynorm, seen = {}, set()
for v in allv:
    c = canon(v)
    if c not in seen:
        seen.add(c)
        bynorm.setdefault(qf(G3, c), []).append(c)
check("A2^(x)3: 2*77607 vectors of norm <= 72, minimum norm 8, no norm = 4 (mod 6)",
      len(allv) == 2 * 77607 and min(bynorm) == 8 and all(k % 6 in (0, 2) for k in bynorm))
GIMG = {v: matvec(G3, v) for l in bynorm.values() for v in l}


def dot3(u, v):
    g = GIMG[v]
    return sum(u[i] * g[i] for i in range(N8))


# Automorphisms of A2^(x)3: Aut(A2) on each tensor factor, and permutations of factors.
AUT2 = [[[a, b], [c, d]] for a, b, c, d in itertools.product(range(-2, 3), repeat=4)
        if gram_change([[a, b], [c, d]], A2) == A2]
I2 = [[1, 0], [0, 1]]
GENS = [[[g[a[0]][b[0]] * I2[a[1]][b[1]] * I2[a[2]][b[2]] for b in IDX[3]] for a in IDX[3]] for g in AUT2]
for perm in [(1, 0, 2), (0, 2, 1)]:
    GENS.append([[1 if a == tuple(b[perm[k]] for k in range(3)) else 0 for b in IDX[3]] for a in IDX[3]])
check("|Aut(A2)| = 12 and all generators preserve A2^(x)3",
      len(AUT2) == 12 and all(gram_change(M, G3) == G3 for M in GENS))


def orbit_reps(vs):
    S, reps = set(vs), []
    while S:
        v = min(S)
        reps.append(v)
        orb, frontier = {v}, [v]
        while frontier:
            w = frontier.pop()
            for M in GENS:
                u = canon(matvec(M, w))
                if u not in orb:
                    orb.add(u)
                    frontier.append(u)
        S -= orb
    return reps


def complement_norm(chosen):
    """Norm of the primitive generator of the orthogonal complement of 7 vectors."""
    M = [GIMG[v] for v in chosen]
    w = [(-1) ** j * det([[r[k] for k in range(N8) if k != j] for r in M]) for j in range(N8)]
    g = 0
    for a in w:
        g = math.gcd(g, a)
    return qf(G3, [a // g for a in w])


REPS = {}


def realizable(ms):
    """Is there an orthogonal basis of a sublattice of A2^(x)3 with sorted norms ms?"""
    first, last = list(ms[:7]), ms[7]
    if any(e not in bynorm for e in first):
        return None
    if first[0] not in REPS:
        REPS[first[0]] = orbit_reps(bynorm[first[0]])   # WLOG the shortest vector is an orbit representative
    hit = []

    def dfs(k, chosen, cand):
        if k == 7:
            n0 = complement_norm(chosen)
            if last % n0 == 0 and math.isqrt(last // n0) ** 2 == last // n0:
                hit.append(list(chosen))
            return
        d = first[k]
        for i, v in enumerate(cand[d]):
            newc = {e: [w for w in (l[i + 1:] if e == d else l) if dot3(v, w) == 0] for e, l in cand.items()}
            if any(len(newc[e]) < first[k + 1:].count(e) for e in newc):
                continue
            dfs(k + 1, chosen + [v], newc)
            if hit:
                return

    for v1 in REPS[first[0]]:
        cand = {e: [w for w in bynorm[e] if w != v1 and dot3(v1, w) == 0] for e in set(first[1:])}
        dfs(1, [v1], cand)
        if hit:
            return hit[0]
    return None


n_cand, realized = 0, []
for Delta in range(16, 289, 16):
    for ms in feasible_norm_multisets(Delta):
        if Delta < 288:
            n_cand += 1
            assert ms[6] <= 72
        if realizable(ms):
            realized.append((Delta, ms))
print("      admissible norm multisets with index < 288:", n_cand)
check("A2^(x)3: no admissible norm multiset with index < 288 is realizable",
      all(D == 288 for D, _ in realized))
check("A2^(x)3: the search does find bases of index 288 (sanity check)",
      any(D == 288 for D, _ in realized))

# ------------------------------------------------------------ A_d^* linear stabilization
for d in range(1, 13):
    P = [[(d + 1) * (i == j) - 1 for j in range(d)] for i in range(d)]
    G = block_diag(P, [[1]])
    U = [[(1 if i == j else 0) for j in range(d)] + [-1] for i in range(d)] + [[1] * d + [1]]
    D = gram_change(U, G)
    ok = is_diag(D) and diag_of(D) == [d + 1] * (d + 1) and det(U) == d + 1
    ok = ok and det(P) == (d + 1) ** (d - 1)
    check(f"U_{d+1}^T (P_{d} + [1]) U_{d+1} = {d+1} I, det = {d+1}", ok)

# ------------------------------------------------------------ Gaussian family H_p
def Hp(p):
    return [[2 * p * p + p + 2, 1], [1, 2 * p * p + 3 * p + 3]]


for p in range(1, 41):
    K, S = p * p + p + 1, 4 * p * p + 4 * p + 5
    H = Hp(p)
    U = [[1, 0, -1, p + 1], [0, 1, -p, -1], [0, -1, -p - 1, -1], [1, 0, 1, -p]]
    D = gram_change(U, block_diag(H, H))
    ok = det(H) == K * S and is_diag(D) and diag_of(D) == [S, S, K * S, K * S] and abs(det(U)) == S
    if not ok or p <= 3 or p == 40:
        check(f"H_{p}: U_p^T (H+H) U_p = diag(S,S,KS,KS), det U_p = S_p = {S}", ok)

# Polynomial identities behind I(H_p)^2 >= 2 S_p - 1, checked on a grid larger than the
# degree in every variable (a polynomial vanishing on such a grid is identically zero).
grid = range(-3, 4)
ok = True
for p, x1, y1, x2, y2 in itertools.product(grid, repeat=5):
    a, c = 2 * p * p + p + 2, 2 * p * p + 3 * p + 3
    K, S = p * p + p + 1, 4 * p * p + 4 * p + 5
    hu = a * x1 * x1 + 2 * x1 * y1 + c * y1 * y1
    hv = a * x2 * x2 + 2 * x2 * y2 + c * y2 * y2
    dot = a * x1 * x2 + x1 * y2 + y1 * x2 + c * y1 * y2
    X = 2 * x1 * x2 + (2 * p + 1) * (x1 * y2 + y1 * x2) - 2 * y1 * y2
    Y = p * x1 * x2 - (x1 * y2 + y1 * x2) - (p + 1) * y1 * y2
    A, B = x1 * x2 + y1 * y2, p * x1 * x2 + (p + 1) * y1 * y2
    ok &= hu * hv == K * X * X + S * Y * Y
    ok &= Y + dot == 2 * K * A
    ok &= X - (2 * p + 1) * dot == -S * B
    ok &= hu * hv - dot * dot == K * S * (x1 * y2 - y1 * x2) ** 2
check("H_p identities: H(u)H(v) = K X^2 + S Y^2, Y+dot = 2KA, X-(2p+1)dot = -SB, Lagrange", ok)


def rank2_index(a, b, c):
    """Exact I of the binary form [[a,b],[b,c]] (reduced, a <= c)."""
    D = a * c - b * b
    best = None
    # start with the trivial bound from u = e1
    def cost(x, y):
        p_, q_ = a * x + b * y, b * x + c * y
        g = math.gcd(p_, q_)
        v = (q_ // g, -p_ // g)
        return abs(x * v[1] - y * v[0])
    best = cost(1, 0)
    # every orthogonal basis has a vector u with |u|^2 <= Delta*sqrt(D);
    # |u|^2 >= (D/c) y^2 and >= (D/a) x^2-type bounds give a finite box.
    bound = Fraction(best) * Fraction(math.isqrt(D) + 1)
    X = math.isqrt(int(bound * c / D)) + 2
    Yb = math.isqrt(int(bound * a / D)) + 2
    for x in range(-X, X + 1):
        for y in range(0, Yb + 1):
            if (x, y) == (0, 0) or (y == 0 and x < 0) or math.gcd(x, y) != 1:
                continue
            if a * x * x + 2 * b * x * y + c * y * y <= bound:
                best = min(best, cost(x, y))
    return best


vals = {p: rank2_index(*(Hp(p)[0] + [Hp(p)[1][1]])) for p in range(1, 16)}
print("      exact I(H_p), p=1..15:", vals)
check("I(H_p)^2 >= 2 S_p - 1 > S_p for p = 1..15 (exact search)",
      all(vals[p] ** 2 >= 2 * (4 * p * p + 4 * p + 5) - 1 for p in vals))
check("I(H_15) = 467", vals[15] == 467)

# ------------------------------------------------------------ rank-2 multiplicativity
# (L (x) B)(x,y) = (a-b) q(x) + (c-b) q(y) + b q(x+y): check the algebraic identity.
ok = True
for a, b, c in [(2, 1, 2), (5, 1, 8), (7, -3, 9), (4, 2, 4)]:
    for (q11, q12, q22) in [(2, 1, 2), (3, 1, 5)]:
        Lg = [[q11, q12], [q12, q22]]
        for x in itertools.product(range(-2, 3), repeat=2):
            for y in itertools.product(range(-2, 3), repeat=2):
                lhs = a * qf(Lg, x) + 2 * b * bil(Lg, x, y) + c * qf(Lg, y)
                s = [x[0] + y[0], x[1] + y[1]]
                rhs = (a - b) * qf(Lg, x) + (c - b) * qf(Lg, y) + b * qf(Lg, s)
                ok &= lhs == rhs
check("binary tensor identity a q(x) + 2b<x,y> + c q(y) = (a-b)q(x) + (c-b)q(y) + b q(x+y)", ok)

print()
print("ALL CHECKS PASSED" if not FAILS else f"{len(FAILS)} FAILED: {FAILS}")
raise SystemExit(1 if FAILS else 0)
