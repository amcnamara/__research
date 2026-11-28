"""Exact controls for clause-block rounding and signed opposite-pair readout."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

from thermal_parity_at_exact_interaction_order import labels, loss


class Instance:
    def __init__(self, rows):
        self.rows = rows
        self.labels = labels(rows)
        self.clauses = [tuple(i for i, (c, _, _) in enumerate(self.labels) if c == j)
                        for j in range(len(rows))]
        self.edges = [(i, j) for i, (a, first, x) in enumerate(self.labels)
                      for j, (b, second, y) in enumerate(self.labels[:i])
                      if a == b or first & second & (x ^ y)]

    def records(self, word):
        return sum(1 << i for i, (_, sites, x) in enumerate(self.labels)
                   if word & sites == x)

    def score(self, selected):
        return selected.bit_count() - sum((selected >> i) & (selected >> j) & 1
                                          for i, j in self.edges)

    def recover(self, selected):
        bound = self.score(selected)
        for i, j in self.edges:
            if selected >> i & selected >> j & 1:
                selected ^= 1 << i
        word = 0
        for i, (_, _, x) in enumerate(self.labels):
            if selected >> i & 1:
                word |= x
        assert self.records(word) & selected == selected
        assert len(self.rows) - loss(word, self.rows) >= selected.bit_count() >= bound
        return word


def tables(instance, draws):
    """Relative occupations can be encoded using an independent fair anchor."""
    assert draws
    n = len(instance.labels)
    p = [Q(sum(mask >> i & 1 for mask in draws), len(draws)) for i in range(n)]
    q = {(i, j): Q(sum(mask >> i & mask >> j & 1 for mask in draws), len(draws))
         for i, j in instance.edges}
    # Compute the physical pair moments from both orientations, including ties.
    physical = [(anchor, [anchor * (1 - 2 * (mask >> i & 1)) for i in range(n)])
                for mask in draws for anchor in (-1, 1)]
    assert all(sum(spins[i] for _, spins in physical) == 0 for i in range(n))
    anchor_pair = [Q(sum(a * s[i] for a, s in physical), len(physical)) for i in range(n)]
    assert p == [(1 - value) / 2 for value in anchor_pair]
    for (i, j), both in q.items():
        spin_pair = Q(sum(s[i] * s[j] for _, s in physical), len(physical))
        assert both == (1 - anchor_pair[i] - anchor_pair[j] + spin_pair) / 4
    return p, q


def partitions(clauses):
    """Enumerate matchings only for the small optimum control."""
    if not clauses:
        yield ()
        return
    first, *rest = clauses
    for tail in partitions(rest):
        yield ((first,),) + tail
    for k, other in enumerate(rest):
        for tail in partitions(rest[:k] + rest[k + 1:]):
            yield ((first, other),) + tail


def block_score(instance, partition, p, q):
    where = {c: i for i, block in enumerate(partition) for c in block}
    return sum(p) - sum(both if where[instance.labels[i][0]] == where[instance.labels[j][0]]
                        else p[i] * p[j] for (i, j), both in q.items())


def block_draws(instance, block, p, q):
    """Construct a feasible table from the reported marginals alone.

    These fixtures select one record per clause, uniformly on its support,
    and all reported internal conflicts have probability zero. A uniform
    bijection between the two supports realizes the needed block constraints.
    """
    groups = [tuple(i for i in instance.clauses[c] if p[i]) for c in block]
    assert all(all(p[i] == Q(1, len(group)) for i in group) for group in groups)
    if len(groups) == 1:
        draws = [1 << i for i in groups[0]]
    else:
        left, right = groups
        assert len(left) == len(right)
        for order in permutations(right):
            if all((max(i, j), min(i, j)) not in q for i, j in zip(left, order)):
                draws = [(1 << i) | (1 << j) for i, j in zip(left, order)]
                break
        else:
            raise AssertionError("no compatible bijection")
    sites = set(i for c in block for i in instance.clauses[c])
    for i in sites:
        assert Q(sum(x >> i & 1 for x in draws), len(draws)) == p[i]
    for (i, j), both in q.items():
        if i in sites and j in sites:
            assert Q(sum(x >> i & x >> j & 1 for x in draws), len(draws)) == both
    return draws


def conditional_round(instance, partition, p, q):
    options = [block_draws(instance, block, p, q) for block in partition]

    def mean(draws):
        return Q(sum(instance.score(sum(masks)) for masks in product(*draws)),
                 prod(len(group) for group in draws))

    initial = mean(options)
    assert initial == block_score(instance, partition, p, q)
    guarantee = initial
    for i, group in enumerate(options):
        best, selected = max((mean(options[:i] + [[mask]] + options[i + 1:]), mask)
                             for mask in group)
        assert best >= guarantee
        guarantee = best
        options[i] = [selected]
    selected = sum(group[0] for group in options)
    assert instance.score(selected) == guarantee
    return instance.recover(selected)


def best_opposite_pairs(instance, p):
    equations = []
    for c, row in enumerate(instance.rows):
        candidates = []
        for left, right in combinations(row, 2):
            u, v = abs(left) - 1, abs(right) - 1
            parity = 1 ^ (left < 0) ^ (right < 0)
            wrong = sum(p[i] for i in instance.clauses[c]
                        if ((instance.labels[i][2] >> u) ^ (instance.labels[i][2] >> v)) & 1 != parity)
            candidates.append((wrong, u, v, parity))
        wrong, u, v, parity = min(candidates)
        assert wrong == 0
        equations.append((u, v, parity))
    return equations


def solve_parities(equations):
    adj = {}
    for u, v, parity in equations:
        adj.setdefault(u, []).append((v, parity))
        adj.setdefault(v, []).append((u, parity))
    bits = {}
    for root in adj:
        if root in bits:
            continue
        bits[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v, parity in adj[u]:
                if v in bits:
                    assert bits[v] == bits[u] ^ parity
                else:
                    bits[v] = bits[u] ^ parity
                    stack.append(v)
    return sum(bit << i for i, bit in bits.items())


def cubic_fixture(gauge):
    # Each edge of K3,3 is an old bit. Each graph vertex tests its three edges.
    scopes = [[3 * i + j + 1 for j in range(3)] for i in range(3)]
    scopes += [[3 * i + j + 1 for i in range(3)] for j in range(3)]
    rows = [tuple(-x if ((j == c % 3) ^ bool(gauge >> (x - 1) & 1)) else x
                  for j, x in enumerate(scope)) for c, scope in enumerate(scopes)]
    ins = Instance(rows)
    words = (gauge, gauge ^ 511)
    assert all(loss(w, rows) == 0 for w in words)
    orbit = [ins.records(w) for w in words]
    p, q = tables(ins, orbit)
    assert all(ins.score(mask) == 6 for mask in orbit)
    assert set(p) == {0, Q(1, 2)} and set(q.values()) == {0}
    scores = {}
    for part in partitions(list(range(6))):
        internal = sum(len(block) == 2 and block[0] < 3 <= block[1] for block in part)
        score = block_score(ins, part, p, q)
        assert score == 6 - Q(9 - internal, 2)
        scores[part] = score
    singletons = tuple((c,) for c in range(6))
    best = max(scores, key=scores.get)
    assert scores[singletons] == Q(3, 2) and scores[best] == 3
    conditional_round(ins, singletons, p, q)
    conditional_round(ins, best, p, q)
    equations = best_opposite_pairs(ins, p)
    assert loss(solve_parities(equations), rows) == 0
    if gauge:
        assert {parity for _, _, parity in equations} == {0, 1}
    return len(scores)


def disjoint_pairs():
    rows = [(1, 2, -3), (-3, 4, 5), (-6, 7, 8), (8, -9, 10)]
    ins = Instance(rows)
    perfect = [ins.records(x) for x in range(1 << 10) if loss(x, rows) == 0]
    assert len(perfect) == 18**2
    p, q = tables(ins, perfect)
    assert set(p) == {Q(1, 6)} and set(q.values()) == {0}
    singletons = tuple((c,) for c in range(4))
    parts = list(partitions(list(range(4))))
    best = max(parts, key=lambda part: block_score(ins, part, p, q))
    assert best == ((0, 1), (2, 3))
    assert block_score(ins, singletons, p, q) == 3
    assert block_score(ins, best, p, q) == 4
    assert loss(conditional_round(ins, best, p, q), rows) == 0


def all_deletions():
    ins = Instance([(1, -2, 3), (-2, 4, 5)])
    size = 1 << len(ins.labels)
    scores = [ins.score(mask) for mask in range(size)]
    counts = 0
    tight = strict = False
    for pair_choices in product(*(combinations(row, 2) for row in ins.rows)):
        wrong = 0
        for i, (c, _, x) in enumerate(ins.labels):
            a, b = pair_choices[c]
            sa = (x >> (abs(a) - 1) & 1) ^ (a < 0)
            sb = (x >> (abs(b) - 1) & 1) ^ (b < 0)
            if sa == sb:
                wrong |= 1 << i
        assert wrong.bit_count() == 4
        for mask in range(size):
            kept = mask & ~wrong
            deleted = (mask & wrong).bit_count()
            difference = scores[kept] - (scores[mask] - deleted)
            assert difference >= 0
            if deleted:
                tight |= difference == 0
                strict |= difference > 0
            counts += 1
    assert tight and strict
    return counts


if __name__ == "__main__":
    matchings = sum(cubic_fixture(gauge) for gauge in (0, 0b010001101))
    disjoint_pairs()
    count = all_deletions()
    print(f"{matchings} cubic clause partitions: singleton score 3/2, paired score 3,"
          " opposite-pair decoder passes all 6 rows in both gauges.")
    print("324 perfect words on disjoint pairs: all 24 marginals are 1/6,"
          " matched-block score and recovered pass count are both 4.")
    print(f"{count} deletion inequalities, including tight and strict cases.")
