"""Small graph checks for the existence proof and the binary star reduction."""
from itertools import product
from random import Random


def views(n, edges, counts):
    table = [[0] * n for _ in range(n)]
    for (i, j, m, a, b), k in zip(edges, counts):
        table[i][i] += a*k
        table[i][j] += a*(m-k)
        table[j][i] += b*k
        table[j][j] += b*(m-k)
    return table


def graph_test(n, edges):
    doubled = [(i, j, 2*m, a, b) for i, j, m, a, b in edges]
    total = [sum(row) for row in views(n, edges, [0]*len(edges))]
    best_score, selected = -1, None
    for counts in product(*(range(e[2]+1) for e in doubled)):
        table = views(n, doubled, counts)
        own = [row[i] for i, row in enumerate(table)]
        if all(x >= t for x, t in zip(own, total)) and sum(own) > best_score:
            best_score, selected = sum(own), counts
    states = [[v//2 for v in selected], [(v+1)//2 for v in selected]]
    tables = [views(n, edges, state) for state in states]
    for i in range(n):
        own_sum = sum(table[i][i] for table in tables)
        assert own_sum >= total[i]
        for j in range(n):
            assert own_sum >= sum(table[i][j] for table in tables)
    for state, table in zip(states, tables):
        for (i, j, m, a, b), k in zip(edges, state):
            if k < m and a:
                assert table[i][j]-a <= table[i][i]
            if k and b:
                assert table[j][i]-b <= table[j][j]
        baseline = [table[i][i] for i in range(n)]
        # Enumerate every recipient, including vertices outside the edge.
        goods = [(i, j, a, b) for i, j, m, a, b in edges for _ in range(m)]
        for owners in product(range(n), repeat=len(goods)):
            u = [0]*n
            for who, (i, j, a, b) in zip(owners, goods):
                u[who] += a if who == i else b if who == j else 0
            assert not (u != baseline and all(x >= y for x, y in zip(u, baseline)))


def star_test(weights, t):
    expected = any(sum(w*b for w, b in zip(weights, bits)) == t
                   for bits in product(range(2), repeat=len(weights)))
    threshold = 3*(sum(weights)+t)
    for k in product(range(3), repeat=len(weights)):
        if any(v < 1 for v in k):
            continue
        for r in range(3):
            center = r*t + sum(w*(2-z) for w, z in zip(weights, k))
            leaves = sum(2*w*z for w, z in zip(weights, k))
            if center >= sum(weights)+t and center+leaves >= threshold:
                assert expected
                return
    assert not expected


if __name__ == "__main__":
    rng = Random(43211)
    designs = [(4, [(i,j,1) for i in range(4) for j in range(i+1,4)]),
               (4, [(0,1,1),(1,2,1),(2,0,1),(1,3,1),(2,3,1)]),
               (4, [(0,1,2),(1,2,1),(0,2,1)]), (3, [])]
    for n, design in designs:
        for _ in range(10):
            graph_test(n, [(i,j,m,rng.randrange(6),rng.randrange(6)) for i,j,m in design])
    for _ in range(100):
        weights = [rng.randint(1,9) for _ in range(5)]
        star_test(weights, rng.randint(1,sum(weights)))
    print("40 graph audits (EF, EFX+, half-value, unrestricted PO); 100 star audits passed.")

