"""Construct the two outcomes by dynamic programming; audit against exhaustive search.
Run 'python reproduce.py'. Python standard library only.
"""
from itertools import product
from random import Random


def utility(m, a, b, k):
    return tuple(a[i] * k[i] + b[i] * (m[i-1] - k[i-1]) for i in range(len(m)))


def doubled_frontier(m, a, b):
    """Maximize doubled welfare subject to each vertex's one-copy total-value floor."""
    n = len(m)
    assert n >= 3 and len(a) == len(b) == n
    assert all(isinstance(x, int) and x >= 0 for x in (*m, *a, *b))
    supply = [2 * q for q in m]
    floor = tuple(a[i] * m[i] + b[i] * m[i-1] for i in range(n))
    best = -1
    answer = None
    for first in range(supply[0] + 1):
        scores = {first: 0}
        back = []
        for i in range(1, n):
            new = {}
            pred = {}
            # Affine dependence on the previous count. As s increases,
            # feasible predecessor counts form a growing prefix.
            previous = 0
            prefix_score = None
            argmax = None
            for s in range(supply[i] + 1):
                base = a[i] * s + b[i] * supply[i-1]
                while previous <= supply[i-1] and base - b[i] * previous >= floor[i]:
                    if previous in scores:
                        candidate = scores[previous] - b[i] * previous
                        if prefix_score is None or candidate > prefix_score:
                            prefix_score, argmax = candidate, previous
                    previous += 1
                if prefix_score is not None:
                    new[s], pred[s] = base + prefix_score, argmax
            scores = new
            back.append(pred)
        for last, partial in scores.items():
            close = a[0] * first + b[0] * (supply[-1] - last)
            if close >= floor[0] and partial + close > best:
                best = partial + close
                path = [last]
                for pred in reversed(back):
                    path.append(pred[path[-1]])
                answer = tuple(reversed(path))
    assert answer is not None
    return answer


def solve(m, a, b):
    s = doubled_frontier(m, a, b)
    x = tuple(q // 2 for q in s)
    y = tuple(q - t for q, t in zip(s, x))
    return s, x, y


def exhaustive_audit(m, a, b):
    s, x, y = solve(m, a, b)
    n = len(m)
    floor = [a[i] * m[i] + b[i] * m[i-1] for i in range(n)]
    double = [2*t for t in m]
    # Cross-check the DP with a separate enumerator of the entire doubled economy.
    max_welfare = max(
        sum(u) for k in product(*(range(t+1) for t in double))
        for u in [utility(double, a, b, k)] if all(v >= f for v, f in zip(u, floor))
    )
    assert sum(utility(double, a, b, s)) == max_welfare
    all_utility = [utility(m, a, b, t) for t in product(*(range(v+1) for v in m))]
    for state in (x, y):
        u = utility(m, a, b, state)
        assert not any(all(w >= w0 for w, w0 in zip(v, u)) and v != u for v in all_utility)
        for i in range(n):
            assert a[i] * (m[i] - state[i]) <= u[i] + a[i]
            assert b[i] * state[i-1] <= u[i] + b[i]
    assert all(u+v >= f for u, v, f in zip(utility(m, a, b, x), utility(m, a, b, y), floor))


if __name__ == "__main__":
    case = ((2, 2, 3), (3, 1, 1), (1, 2, 2))
    s, x, y = solve(*case)
    print("worked example", case, "doubled left counts", s)
    for k in (x, y):
        print("left counts", k, "utilities", utility(*case, k))
    rng = Random(27913)
    for n in (3, 4, 5):
        for t in range(80):
            m = tuple(rng.randint(1, 3) for _ in range(n))
            a = tuple(rng.randint(0, 6) for _ in range(n))
            b = tuple(rng.randint(0, 6) for _ in range(n))
            exhaustive_audit(m, a, b)
        print(n, "vertices: 80 exhaustive audits passed")

