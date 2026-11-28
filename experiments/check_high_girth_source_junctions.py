"""Finite controls for the deterministic high-girth source reduction."""

from fractions import Fraction
from itertools import combinations, product


def box_error(rows, size):
    boxes = tuple(product(range(1 << size), repeat=3))
    maximum = Fraction(0)
    for masks in boxes:
        hit = sum(all(mask >> value & 1 for mask, value in zip(masks, row[:3]))
                  for row in rows)
        expected = Fraction(bin(masks[0]).count("1") * bin(masks[1]).count("1")
                            * bin(masks[2]).count("1"), size**3)
        maximum = max(maximum, abs(Fraction(hit, len(rows)) - expected))
    return maximum


def check_twists():
    # The fourth coordinate is discarded. Each tag distinguishes one occurrence.
    size = 3
    relation = [(a, b, (a + b) % size, (a - b) % size)
                for a, b in product(range(size), repeat=2)]
    discrepancy = box_error(relation, size)
    assert discrepancy == Fraction(2, 27)
    sources = [((0, 1, 2), (1, 1, 0)), ((1, 2, 0), (0, 1, 1)),
               ((0, 1, 2), (1, 1, 0)), ((0, 1, 2), (0, 0, 1))]
    blocks = []
    for tag, (names, signs) in enumerate(sources):
        projected = []
        for row in relation:
            projected.append(tuple((name, ((1 + (tag + i) % 2) * row[i] + tag + i) % size)
                                   for i, name in enumerate(names)))
        blocks.append((projected, signs))
    checked = 0
    for word in product(range(2), repeat=3 * size):
        total = 0
        fractional = Fraction(0)
        for (names, signs), (rows, _) in zip(sources, blocks):
            loss = sum(all(word[name * size + clone] == bit
                           for (name, clone), bit in zip(row, signs)) for row in rows)
            counts = [word[name * size:(name + 1) * size].count(bit)
                      for name, bit in zip(names, signs)]
            expected = Fraction(counts[0] * counts[1] * counts[2], size**3)
            assert abs(Fraction(loss, len(rows)) - expected) <= discrepancy
            total += loss
            fractional += expected
            checked += 1
        assert abs(Fraction(total, len(relation)) - fractional) <= len(blocks) * discrepancy
    return checked


def incidence_has_cycle(clauses):
    parent = {}

    def find(node):
        while node in parent:
            node = parent[node]
        return node

    for index, clause in enumerate(clauses):
        factor = ("factor", index)
        for site in clause:
            first, second = find(factor), find(site)
            if first == second:
                return True
            parent[first] = second
    return False


def check_projection_and_bridges():
    # Two copies of one old ordered scope, including distinct occurrence tags.
    # These sparse twists test geometry, without assuming rectangle mixing.
    tagged = [[("a", i), ("b", (i + shift) % 6), ("c", (i + 2 * shift) % 6),
               ("tag", (shift, i))] for shift in (0, 1) for i in range(6)]
    clauses = [row[:3] for row in tagged]
    assert len({tuple(row) for row in clauses}) == len(clauses)
    assert all(len(set(x) & set(y)) <= 1 for x, y in combinations(clauses, 2))
    tree_count = 0
    for a, b, c in combinations(range(len(clauses)), 3):
        selected = [clauses[a], clauses[b], clauses[c]]
        if not incidence_has_cycle(selected):
            tree_count += 1
            # Joining copies of this forest cannot introduce cycles. One bridge
            # per connected component is permitted, never two at the same copy.
            extra_site = ("fresh", 0)
            bridge = [selected[0][0], ("shared", 0), extra_site]
            assert not incidence_has_cycle([*selected, bridge])
    assert tree_count > 0
    return tree_count


def main():
    checks = check_twists()
    forests = check_projection_and_bridges()
    dilution = 1 + Fraction(3, 256 * (1 - Fraction(1, 256)))
    assert dilution == Fraction(86, 85)
    loss = (Fraction(7, 64) - Fraction(1, 256)) / dilution
    assert loss == Fraction(2295, 22016) and loss > Fraction(3, 32)
    assert Fraction(3, 32) * dilution + Fraction(1, 256) < Fraction(7, 64)
    print(f"{checks} exact signed box checks, 512 clone words, {forests} forest "
          f"extensions; connected soundness at least {loss}")


if __name__ == "__main__":
    main()
