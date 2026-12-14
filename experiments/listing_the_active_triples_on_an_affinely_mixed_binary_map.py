"""Read a signed three-CNF for each viable orientation of a mixed chart.

The choices give equivalent witness tests. They need not all describe
actual hidden coordinate changes of the public quadratic equations.
"""
from dataclasses import dataclass
from itertools import combinations

from ordering_old_bits_of_the_affinely_mixed_cubic_relation import (
    change, ordered, orders,
)
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, recover, values,
)


def indicator(masks, scope, forbidden):
    """Both bit masks use the entire ordered list of old positions."""
    if forbidden & ~scope:
        raise ValueError("invalid corner")
    return sum(1 << j for j, m in enumerate(masks)
               if not m & ~scope and m & forbidden == forbidden)


@dataclass
class Corners:
    chart: object
    order: list
    inverse: Span
    clauses: dict

    def accepts(self, word):
        if not 0 <= word < 1 << self.chart.n:
            raise ValueError("bad old word")
        return all(word & scope not in denied for scope, denied in self.clauses.items())

    def lift(self, word):
        if not self.accepts(word):
            raise ValueError("false clause")
        return self.chart.lift(self.inverse.solve(word))


def presentations(chart):
    relation = chart.cubics()
    masks, _ = relation
    for order in orders(ordered(chart)):
        inverse, rows = change(chart, relation, order)
        W = Span(rows)
        clauses, generators = {}, []
        for j, scope in enumerate(masks):
            if scope.bit_count() != 3 or not any(row >> j & 1 for row in rows):
                continue
            corners = []
            sites = list(bits(scope))
            for c in range(8):
                word = sum(1 << sites[i] for i in bits(c))
                f = indicator(masks, scope, word)
                if not W.residue(f):
                    corners.append(word)
                    generators.append(f)
            clauses[scope] = tuple(corners)
        if len(Span(generators).basis) == len(W.basis):
            yield Corners(chart, order, inverse, clauses)


def numbered_triples(N, rows):
    return list(presentations(recover(N, rows)))


def same_map():
    # This masked target changes the assignment of an entire signed row
    # between the two triples. Reindex its hidden slack terms explicitly.
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
    from recovering_the_activated_cubic_system_from_one_hidden_map import multiply
    active, other = (0, 4, 8), (0, 8, 12)
    N, rows, names = hidden(4, active, 664)
    r, w = names[2], list(names[-32:])
    a, y = names[0], names[3:-32]
    scopes = [()]+[(i,) for i in range(4)]+list(combinations(range(4), 2))
    triples = list(combinations(range(4), 3))
    terms = dict(zip(scopes+triples, [a]+y, strict=True))

    def readout(j):
        tri = triples[j//8]
        ans = 0
        for c in range(8):
            if (c & (j % 8)) == j % 8:
                ans ^= terms[tuple(tri[i] for i in bits(c))]
        return ans

    v = w[:]
    v[4], v[12] = w[12], w[4] ^ w[0] ^ w[8]
    assert len(Span(f >> 1 for f in names[:-32]+v).basis) == N
    A = [multiply(N, r, f) ^ (readout(j) if j in active else 0)
         for j, f in enumerate(w)]
    B = [multiply(N, r, f) ^ (readout(j) if j in other else 0)
         for j, f in enumerate(v)]
    assert B[4] == A[12] and B[12] == A[4] ^ A[0] ^ A[8]
    assert all(a == b for i, (a, b) in enumerate(zip(A, B)) if i not in (4, 12))
    assert all(not Span(rows).residue(f) for f in A+B)
    spaces = numbered_triples(N, rows)
    assert spaces and any(sorted(map(len, z.clauses.values())) == [2, 2]
                          for z in spaces)
    print("same physical rows", active, other, "maximal", 4)


if __name__ == "__main__":
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
    from check_hidden_interval_activations_without_linear_pruning import growth, reading
    same_map()
    for n in range(4, 8):
        for yes in (False, True):
            active, goal = growth(n, yes)
            N, rows, names = hidden(n, active, 473)
            spaces = numbered_triples(N, rows)
            scope_list = list(combinations(range(n), 3))
            assert spaces
            expected = {sum(1 << i for i in scope_list[j//8]) for j in active}
            found = False
            for z in spaces:
                accepted = [v for v in range(1 << n) if z.accepts(v)]
                assert len(accepted) == int(yes)
                for v in accepted:
                    word = z.lift(v)
                    assert values(names[3:3+n], (word << 1) | 1) == goal
                if reading(z.chart, names, z.order) == [1 << j for j in range(n)]:
                    assert set(z.clauses) == expected
                    found = True
            assert found
            print("sign", n, int(yes), len(expected), "triples", len(spaces),
                  "lists", [sum(map(len, z.clauses.values())) for z in spaces])
