"""Exhaustive check of Theorem 8.2 using labelled subspaces as bit masks."""
from itertools import combinations


def codes(n, k):
    """Generate each k-space once via its reduced row echelon basis."""
    for pivots in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p + 1, n) if j not in pivots]
        for bits in range(1 << len(free)):
            rows = [1 << p for p in pivots]
            for index, (i, j) in enumerate(free):
                if bits >> index & 1:
                    rows[i] |= 1 << j
            yield span(rows)


def span(rows):
    space = {0}
    for x in rows:
        space |= {v ^ x for v in space}
    return space


def recover(X, r, ask):
    """Return a kernel basis. Only ask(S) has access to the unknown code."""
    if not r:
        return X
    if len(X) == r:
        return []
    if len(X) == r + 1:
        return [sum(x for x in X if ask(sum(X) ^ x))]
    if r == 1:
        outside = [x for x in X if ask(x)]
        return [x if x not in outside else x | outside[0]
                for x in X if x != outside[0]]

    t = next((i for i in range(r - 1, 0, -1) if ask(sum(X[:i]))), 0)
    B = X[:t]

    def relation(basis, x):
        return x | sum(b for b in basis if ask((sum(basis) ^ b) | x))

    if t < r - 1:
        return [relation(B, X[t])] + recover(X[:t] + X[t+1:], r, ask)
    outside = [x for x in X[t:] if ask(sum(B) | x)]
    p = outside[0]
    return [relation(B, x) if x not in outside else
            x | p | sum(b for b in B if ask((sum(B) ^ b) | p | x))
            for x in X[t:] if x != p]


def check(n, k):
    r = n - k
    target = 0 if k*r == 0 else n if min(k, r) == 1 else k*r + 2
    count = worst = 0
    for code in codes(n, k):
        used = 0

        def independent(S):
            nonlocal used
            used += 1
            return all(v & S != v for v in code if v)

        basis = recover([1 << i for i in range(n)], r, independent)
        assert len(basis) == k and span(basis) == code and used <= target
        worst = max(worst, used)
        count += 1
    assert worst == target == (count - 1).bit_length()
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    total = sum(check(n, k) for n in range(1, 8) for k in range(n + 1))
    assert total == 32501
    print(f"Verified reconstruction and exact worst-case depth for {total} codes.")
