"""Code lattice finite checks. Run with python3 verify_code_lattices.py.

Ordinary frames are enumerated independently of the proof. Profile and
marked-oracle checks use the proved price formula. No finite check here
replaces the arbitrary-rank argument.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt, prod


def constants():
    # Lower bounds to log from atanh, upper bound from alternating series.
    def lower(t, steps=1):
        z = (t - 1) / (t + 1)
        return 2 * sum(z**i / i for i in range(1, 2*steps, 2))

    goal = Q(29, 100)
    assert sum((-1)**(i+1)*Q(1, i*3**i) for i in range(1, 6)) < goal
    assert Q(1207, 1000)**2 < Q(1207, 1000) + Q(1, 4)
    assert Q(3, 2)*lower(Q(4207, 1000)**2 / 12, 2) > 2*goal
    assert Q(5, 4)*lower(Q(51, 10)**2 / 20) > Q(8, 25)
    assert Q(5, 8)-Q(1, 100)+Q(20, 51) > 1
    assert Q(1, 4)-Q(1, 400)+Q(40, 51) > 1
    assert Q(99, 100)+Q(5, 51) > 1
    assert min(Q(5, 18)+Q(8, 500), Q(1, 3)-Q(1, 25),
               Q(2, 5)*Q(5, 18)+Q(3, 5)*Q(8, 25),
               Q(8, 50)+Q(5, 36)) > goal


def spaces(n):
    # Adjoin one coset at a time, deduplicating subspaces at each rank.
    level = {frozenset([0])}
    while level:
        yield from level
        level = {C.union(x ^ y for y in C)
                 for C in level for x in range(1, 1 << n) if x not in C}


def blocks(n, C):
    rem = {1 << i for i in range(n)} - C
    groups = []
    while rem:
        i = min(rem)
        group = {j for j in rem if i ^ j in C}
        groups.append(sum(group))
        rem -= group
    return groups


def profile(n, C):
    groups = blocks(n, C)
    zeros = ((1 << n)-1) ^ sum(groups)
    dims, prices = [], []
    for S in range(1 << n):
        dim = sum(x & S == x for x in C).bit_length()-1
        dims.append(dim)
        prices.append(dim-(S & zeros).bit_count()
                      -sum((S & g).bit_count()//2 for g in groups))
    return tuple(dims), tuple(prices)


def marked(n, dims):
    # Reconstruct the entire kernel using one-bit independence queries.
    T = 0
    for i in range(n):
        if not dims[T | 1 << i]:
            T |= 1 << i
    C = {0}
    for j in range(n):
        if T >> j & 1:
            continue
        v = 1 << j
        for i in range(n):
            if T >> i & 1 and not dims[(T ^ (1 << i)) | (1 << j)]:
                v |= 1 << i
        C |= {x ^ v for x in C}
    return C


def fibre(n, C, prices):
    # Reconstruct the forced summands by swapping edge vertices. Count
    # the completions from isolated triangles and silent labelled points.
    edges = {x for x, p in enumerate(prices) if p and
             all(not prices[x ^ (1 << i)] for i in range(n) if x >> i & 1)}
    silent = sum(all(not (x >> i & 1) for x in edges) for i in range(n))
    ways = [1, 2]
    for i in range(2, silent+1):
        ways.append(2*ways[-1] + (i-1)*ways[-2])
    trees = [x for x in edges if x.bit_count() == 3 and
             all(x == y or not x & y for y in edges)]
    pairs = {x ^ y for x, y in combinations(edges, 2) if (x ^ y).bit_count() == 2}
    assert pairs <= C
    circuits = {x for x in edges if all(x & y != y for y in pairs)} - set(trees)
    assert circuits <= C
    visible = 0
    for x in edges - set(trees):
        visible |= x
    recovered = {0}
    for v in pairs | circuits:
        recovered |= {x ^ v for x in recovered}
    assert recovered == {x for x in C if x & visible == x}
    return ways[silent] * (1 << len(trees))


@lru_cache(None)
def ball(n, limit):
    # Exactly one orientation of each nonzero integer vector.
    rows = []
    def visit(v, room, mask, started):
        if len(v) == n:
            if started:
                rows.append((limit-room, v, mask))
            return
        h = isqrt(room)
        for a in range(-h if started else 0, h+1):
            visit(v+(a,), room-a*a, mask | ((a & 1) << len(v)), started or a != 0)
    visit((), limit, 0, False)
    return sorted(rows)


def frames(n, C, g):
    # Check all frames of index at most 2^g, without assuming the shape.
    k = len(C).bit_length()-1
    cap = 4**(n-k+g)
    s = sum((1 << i) in C for i in range(n))
    m = k-g-s
    # At most s units. Unit and pair directions in zero columns use
    # at most s dimensions together. Elsewhere two pair supports
    # sharing one coordinate cannot be orthogonal, so at most 2m
    # more directions of norm squared two occur. Bound any one
    # squared length by bounding the product of the other n-1.
    rest = max(0, n-1-s)
    bound = cap // (2**min(rest, 2*m) * 3**max(0, rest-2*m))
    pool = [(a, x) for a, x, mask in ball(n, bound) if mask in C]

    def extend(prefix, rest, budget):
        d = n-len(prefix)
        if d == 0:
            assert budget == 1
            assert [a for a, _ in prefix] == [1]*s+[2]*(2*m)+[4]*(n-s-2*m)
            return 1
        total = 0
        for j, (a, x) in enumerate(rest):
            if a**d > budget:
                break
            if budget % a:
                continue
            # A full product must be a square multiple of covolume^2.
            # To avoid assuming the answer, check all smaller indices
            # separately in the outer loop below.
            tail = [(b, y) for b, y in rest[j+1:] if b <= budget//a
                    and sum(t*u for t, u in zip(x, y)) == 0] if d > 1 else []
            if d == 1 and a != budget:
                continue
            total += extend(prefix+[(a, x)], tail, budget//a)
        return total

    for delta in range(1, 2**g):
        assert extend([], pool, delta**2 * 4**(n-k)) == 0
    count = extend([], pool, cap)
    assert count > 0
    return count


def log_bounds(x):
    """Natural log bounds via atanh, with rational geometric tail."""
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    # Avoid high powers of the large denominators of K.
    scale = 1 << 80
    num = int(x * scale)
    left, right = Q(num, scale), Q(num+1, scale)
    def partial(y):
        z = (y-1)/(y+1)
        s = 2 * sum(z**i / i for i in range(1, 80, 2))
        return s, s + 2*z**81/(81*(1-z*z))
    return partial(left)[0], partial(right)[1]


def cutoffs():
    log2 = log_bounds(Q(2))[0]
    assert 2*log_bounds(Q(7, 2))[0] > Q(5, 2)
    for p, m in ((3, 12), (5, 55), (7, 122), (11, 336), (13, 480), (17, 844)):
        B = p*p
        w = B-1
        K = Q(B, w)**m
        u = Q(7*w, 2*B)/K
        assert 0 < u < 1 and K < m+1
        D = log_bounds(Q(7*w, 4*B))[0]
        g = log_bounds(Q(B, w))[1] - Q(w-1, B*B)*log2
        rhs = min(D, u*D-(1-u)*log_bounds(1-u)[1])
        rhs += w*log2*max(0, w-K)/(B*B)
        assert rhs > m*g
        print("Hamming certificate", p, m, "slack exceeds", int(10**6*(rhs-m*g)), "/ 1000000")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def rank_mod(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for i, a in enumerate(v):
            a %= p
            if not a:
                continue
            if i not in pivots:
                pivots[i] = [x*pow(a, -1, p) % p for x in v]
                break
            v[:] = [(x-a*y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def paley():
    for p in range(5, 102):
        if any(p % a == 0 for a in range(2, isqrt(p)+1)):
            continue
        chi = [pow(i, (p-1)//2, p) for i in range(p)]
        chi = [-1 if v == p-1 else v for v in chi]
        cols = [tuple(chi[(i-j) % p] for i in range(p)) for j in range(p)]
        unit = (1,)*p
        frame = [x+(1,) for x in cols] + [unit+(0,)]
        assert all(dot(a, a) == p for a in frame)
        assert all(dot(a, b) == 0 for a, b in combinations(frame, 2))
        assert rank_mod(cols+[unit], p) == (p+1)//2
        if (p-1) & (p-2) == 0:
            # Lift a balanced binary tree on the first p-1 coordinates.
            ordinary = [unit, cols[-1]]
            size = 2
            while size <= p-1:
                for j in range(0, p-1, size):
                    halves = [1]*(size//2) + [-1]*(size//2)
                    ordinary.append(tuple(sum(halves[k]*cols[j+k][i]
                                              for k in range(size)) for i in range(p)))
                size *= 2
            assert len(ordinary) == p
            assert all(dot(a, b) == 0 for a, b in combinations(ordinary, 2))
            assert prod(dot(a, a) for a in ordinary) == p**(p-1)*4**(p-2)
    print("Character frames and ranks verified for primes 5 through 101")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    constants()
    cutoffs()
    paley()
    for n in range(1, 7):
        observed = Counter()
        predicted = {}
        profiles = {}
        count = 0
        orbit = {}
        for C in spaces(n):
            dims, costs = profile(n, C)
            assert marked(n, dims) == C
            signature = tuple(x > 0 for x in costs)
            assert profiles.setdefault(signature, costs) == costs
            observed[signature] += 1
            predicted[signature] = fibre(n, C, costs)
            if C not in orbit:
                total = frames(n, C, costs[-1])
                for perm in permutations(range(n)):
                    image = frozenset(sum(1 << j for i, j in enumerate(perm)
                                          if x >> i & 1) for x in C)
                    orbit[image] = (costs[-1], total)
            assert orbit[C][0] == costs[-1]
            count += orbit[C][1]
        assert observed == predicted
        print(n, sum(observed.values()), len(profiles), count)


if __name__ == '__main__':
    main()
