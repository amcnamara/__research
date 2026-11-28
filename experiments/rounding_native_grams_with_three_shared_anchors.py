"""Exact controls for three-anchor native signed NAE rounding."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def signs(count):
    return product((-1, 1), repeat=count)


def minor(gram, sites):
    """Laplace expansion on these small principal minors."""
    def determinant(rows):
        if not rows:
            return 1
        return sum(
            (-1) ** j * value * determinant([r[:j] + r[j + 1:] for r in rows[1:]])
            for j, value in enumerate(rows[0])
        )

    return determinant([[gram[i][j] for j in sites] for i in sites])


def pair_sum(gram, sites, word):
    return sum(
        gram[sites[i]][sites[j]] * word[i] * word[j]
        for i, j in combinations(range(len(sites)), 2)
    )


def four_site_law(gram, sites):
    offsets = {x: 1 + pair_sum(gram, sites, x) for x in signs(4)}
    lower = max(-d for x, d in offsets.items() if prod(x) == 1)
    upper = min(d for x, d in offsets.items() if prod(x) == -1)
    assert lower <= upper
    t = (lower + upper) / 2
    mass = {x: (d + t * prod(x)) / 16 for x, d in offsets.items()}
    assert min(mass.values()) >= 0 and sum(mass.values()) == 1
    for a, b in combinations(range(4), 2):
        assert sum(q * x[a] * x[b] for x, q in mass.items()) == gram[sites[a]][sites[b]]
    return mass


def rounded_law(gram, anchors):
    outside = [i for i in range(len(gram)) if i not in anchors]
    q = {s: (1 + pair_sum(gram, anchors, s)) / 8 for s in signs(3)}
    tables = {i: four_site_law(gram, anchors + (i,)) for i in outside}
    for table in tables.values():
        for s, mass in q.items():
            assert table[s + (-1,)] + table[s + (1,)] == mass
    law = {}
    for word in signs(len(gram)):
        s = tuple(word[a] for a in anchors)
        if q[s]:
            law[word] = q[s] * prod(tables[i][s + (word[i],)] / q[s] for i in outside)
    assert sum(law.values()) == 1
    return law


def raw_loss(word, rows):
    return F(sum(len({word[i] * a for i, a in zip(sites, literals)}) == 1
                 for sites, literals in rows), len(rows))


def check_full_rank():
    original = (1, 1, 1, -1, -1)
    n = len(original)
    delta = F(1, 1000)
    gram = [[(1 - delta) * original[i] * original[j]
             + delta * (1 if i == j else F(-1, 4)) for j in range(n)] for i in range(n)]
    assert all(minor(gram, tuple(range(k))) > 0 for k in range(1, n + 1))
    assert sum(map(sum, gram)) == 1 - delta < min(sum(w) ** 2 for w in signs(n))

    triples = list(combinations(range(n), 3))
    rows = [(sites, literals) for sites in triples for literals in signs(3)
            if literals[0] == 1 and len({original[i] * a for i, a in zip(sites, literals)}) > 1]
    assert all(sum(i in sites for sites, _ in rows) * n == 3 * len(rows) for i in range(n))
    assert min(1 + pair_sum(gram, sites, s) for sites in triples for s in signs(3)) >= 0
    predicted = sum((1 + pair_sum(gram, sites, a)) / 4 for sites, a in rows) / len(rows)

    weighted_residual = 0
    sum_weights = 0
    best = None
    for anchors in triples:
        det = minor(gram, anchors)
        rho = [0 if i in anchors else minor(gram, anchors + (i,)) / det for i in range(n)]
        residual = sum(rho) / n
        weighted_residual += det * residual
        sum_weights += det
        law = rounded_law(gram, anchors)
        for i, j in combinations(range(n), 2):
            corr = sum(p * word[i] * word[j] for word, p in law.items())
            assert abs(corr - gram[i][j]) <= rho[i] + rho[j]
        expected = sum(p * raw_loss(word, rows) for word, p in law.items())
        assert expected <= predicted + F(3, 2) * residual
        # Conditional expectation over the anchor pattern and then the other sites.
        def mean_loss(items):
            return sum(p * raw_loss(w, rows) for w, p in items) / sum(p for _, p in items)
        groups = {}
        for word, p in law.items():
            if p:
                groups.setdefault(tuple(word[i] for i in anchors), []).append((word, p))
        pool = min(groups.values(), key=mean_loss)
        for i in range(n):
            groups = {}
            for word, p in pool:
                groups.setdefault(word[i], []).append((word, p))
            pool = min(groups.values(), key=mean_loss)
        assert len(pool) == 1 and raw_loss(pool[0][0], rows) == 0
        if best is None or residual < best[0]:
            best = residual, expected, anchors

    # Weight 1/n on every endpoint. Express each weighted principal minor
    # as the unweighted one times n**(-order).
    fourth_sum = sum(minor(gram, q) for q in combinations(range(n), 4))
    assert weighted_residual / sum_weights == 4 * fourth_sum / (n * sum_weights)
    assert best[0] <= weighted_residual / sum_weights <= 4 * delta
    print(f"Full-rank nonclassical Gram, squared sum {sum(map(sum, gram))}.")
    print(f"{len(triples)} anchors, {len(rows)} rows, predicted loss {predicted}.")
    print(f"Minimum residual {best[0]}, rounded mean {best[1]}, decoded loss 0.")


def check_rank_three():
    # A mixture of three words has three independent column directions.
    words = ((1, 1, -1, -1, 1), (1, -1, 1, -1, -1), (1, -1, -1, 1, 1))
    gram = [[F(sum(w[i] * w[j] for w in words), 3) for j in range(5)] for i in range(5)]
    checked = 0
    for anchors in combinations(range(5), 3):
        if not minor(gram, anchors):
            continue
        law = rounded_law(gram, anchors)
        assert sum(p > 0 for p in law.values()) <= 8
        for i, j in combinations(range(5), 2):
            assert sum(p * w[i] * w[j] for w, p in law.items()) == gram[i][j]
        checked += 1
    assert checked
    print(f"Rank-three exact recovery on all {checked} independent anchor triples.")


def check_deficit():
    delta = F(1, 100)
    baseline = (1, 1, -1, 1, -1)
    directions = (0, 1, 2, 0, 2)
    n = len(baseline)
    gram = [[(1 - delta) * baseline[i] * baseline[j]
             + delta * (1 if directions[i] == directions[j] else F(-1, 2))
             for j in range(n)] for i in range(n)]
    triples = list(combinations(range(n), 3))
    epsilon = -min(1 + pair_sum(gram, sites, s) for sites in triples for s in signs(3))
    assert epsilon == delta / 2
    assert all(minor(gram, sites) == 0 for sites in combinations(range(n), 4))
    repaired = [[(gram[i][j] + epsilon * (i == j)) / (1 + epsilon)
                 for j in range(n)] for i in range(n)]
    for sites in triples:
        for s in signs(3):
            before = (1 + pair_sum(gram, sites, s)) / 4
            after = (1 + pair_sum(repaired, sites, s)) / 4
            assert after == (before + epsilon / 4) / (1 + epsilon) and after >= 0
        rounded_law(repaired, sites)
    print(f"Rank-three input at deficit {epsilon}, all repaired local laws verified.")


if __name__ == "__main__":
    check_full_rank()
    check_rank_three()
    check_deficit()
