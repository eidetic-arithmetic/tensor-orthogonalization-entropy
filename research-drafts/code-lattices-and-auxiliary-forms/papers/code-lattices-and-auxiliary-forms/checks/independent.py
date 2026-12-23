"""Independent rational enclosure for Lemmas 14.1 and 14.3. Python 3.10+."""
from fractions import Fraction as Q
from functools import cache
from math import floor

@cache
def lower_log(x):
    # Range reduction keeps the series variable at most 1/3.
    if x < 1:
        raise ValueError(x)
    if x > 2:
        return lower_log(x / 2) + lower_log(Q(2))
    z = (x - 1) / (x + 1)
    return 2 * sum(z**i / i for i in range(1, 26, 2))

@cache
def loss(x):
    return x * lower_log(1 / x)

@cache
def energy(x, k):
    t = x * k
    return (t - floor(t + Q(1, 2))) ** 2 / x

def certify(B, high=False, universal=False):
    nine = B == 9
    tests = (1, 2) if nine else (1, 2, 3, 4, 6)
    left, right = Q(1, 20 if nine else 10), Q(5, 6)
    cuts = {Q(2*j+1, 2*k) for k in tests for j in range(k)}
    cuts = sorted({left, right, Q(1, 4)} | {x for x in cuts if left < x < right})
    scale = Q(1061, 1000) if nine else Q(2*B-1, 2*B-2)
    cap = Q(1) if universal else 1 - Q(1, B-1)
    budget = Q(1) if B == 121 or universal else scale * (Q(3, 4) if nine and not high else cap)
    factor = (Q(106, 100) if high else Q(991, 1000)) if nine else Q(1)
    @cache
    def cost(u, v):
        return min(loss(u), loss(v)) * (factor if u >= Q(1,4) else 1)
    cells = list(zip(cuts, cuts[1:]))
    # Generate only ordered multisets within budget. Positive lower costs
    # give a finite depth without assuming a maximum number of entries.
    def seed(start, box, slack):
        yield box
        for i in range(start, len(cells)):
            rest = slack - cost(*cells[i])
            if rest >= 0:
                yield from seed(i, box + [cells[i]], rest)
    count = 0
    for root in seed(0, [], budget):
        stack = [root]
        while stack:
            box = stack.pop()
            count += 1
            F = sum(cost(*c) for c in box)
            if F > budget:
                continue
            tail = left
            for _ in range(12):
                if loss(tail * Q(4,5)) <= budget-F:
                    break
                tail *= Q(4,5)
            L = lower_log(1/tail)
            # U = small mass, V = missing large mass. U L + 5V/6 <= slack.
            # Enumerate each possible integer N = a + central mass + U - V.
            lo = sum(u for u,v in box)
            hi = sum(v for u,v in box)
            amin = F/scale
            integers = range(-floor(-(lo+amin-(budget-F)*Q(6,5))),
                             floor(hi+cap+(budget-F)/L)+1)
            def excluded(N):
                A = cap if N is not None else Q(1)
                if N is not None:
                    A = min(A, N-lo+(budget-F)*Q(6,5))
                for _ in range(6):
                    if N is not None and A < amin:
                        return True
                    slack = budget-F if N is None else min(budget, scale*A)-F
                    old = A
                    for k in tests:
                        E = sum(max(energy(u,k),energy(v,k)) for u,v in box)
                        need = (1-Q(1,B)-E)/k**2 - A/B
                        # need <= U + V/5. A free upper bound uses either tail.
                        if need > slack*max(1/L,Q(6,25)):
                            return True
                        if N is not None and L < Q(25,6):
                            vmax = (slack-L*need)/(Q(5,6)-L/5)
                            A = min(A, N-lo-need+Q(6,5)*vmax)
                    if old == A:
                        break
                return False
            if all(excluded(n) for n in ([None] if B == 121 else integers)):
                continue
            if not box or count > 100000:
                raise ArithmeticError((B, box))
            j = max(range(len(box)), key=lambda i: box[i][1]/box[i][0])
            u,v = box[j]
            m = (u+v)/2
            for piece in ((u,m),(m,v)):
                stack.append(box[:j]+[piece]+box[j+1:])
    print(B, 'high' if high else 'low' if nine else 'plain', count)

if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ["--four"]:
        for B in (16, 25, 36, 49):
            certify(B, universal=B == 49)
    else:
        certify(9)
        certify(9, True)
        for B in range(16, 122):
            certify(B)
