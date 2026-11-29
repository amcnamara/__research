"""Check the planar loss brackets, lifted witnesses, and certified unpinned readout."""

from fractions import Fraction
from itertools import combinations, product

from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from planar_old_scopes_for_the_robust_row_mean import grouped_tables, planar_estimate, planar_numbered
from positive_wire_contraction_for_the_robust_row_mean import contract, row_estimate
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


def grid(side, variants, frustrated=False):
    name = lambda x, y: 1+side*x+y
    edges = [(name(x,y), name(i,j)) for x, y in product(range(side), repeat=2)
             for i,j in ((x+1,y),(x,y+1)) if i < side and j < side]
    clauses = []
    for index, (u, v) in enumerate(edges):
        z = side*side+index+1
        b = ((u % 3 == 0) ^ (v % 3 == 0)) ^ (frustrated and index == 1)
        for bits in product((0, 1), repeat=3):
            row = tuple(-a if bit else a for a, bit in zip((u,v,z),bits))
            clauses.extend([row]*(variants+int((bits[0]^bits[1]) != b)))
    return clauses, len(edges)


def unary_cliques():
    records = []
    for size in (6, 10, 20):
        for mixed in (False, True):
            old = []
            for a, b in combinations(range(1, size+1), 2):
                target = (b % 2) if mixed else (a % 2)
                for y, z in product((-1, 1), repeat=2):
                    old.append((a if target else -a, y*b, z*(size+1)))
            # Every original scope is nonconstant. Its value depends only on a.
            # Alternating the preferred bits makes an extensive positive optimum.
            expected = sum(t//2 for t in range(1, size)) if mixed else 0
            tables, base = grouped_tables(old)
            assert base == expected and all(len(t.sites) == 1 for t in tables.values())
            g = 2*len(old) + sum(v>0 for row in old for v in row)
            score, radius, word, past = planar_estimate(old, g, 4240*g)
            assert past[-1][1] == past[-1][2] == expected and radius < Fraction(1, 1<<22)
            if mixed and size >= 10:
                assert 32*expected >= 3*len(old)
            records.append((size, mixed, len(old), expected))
    return records


def main():
    layouts = []
    for variant, frustrated in ((0,False), (0,True), (2,False)):
        old, edges = grid(2, variant, frustrated)
        lift = RobustMatchingLift(old, 13)
        p, radius, decoded, word, history = planar_numbered(raw_parity_rows(lift))
        exact, _, _ = contract(decoded, sorted(word))
        assert exact == variant*edges+int(frustrated)
        assert history[-1][1] <= exact <= history[-1][2]
        assert radius < Fraction(1, 1<<22)
        point, bound = row_estimate(len(old), len(lift.gates), 4*len(lift.base), exact)
        assert p-radius <= point-bound and point+bound <= p+radius
        rebuilt = RobustMatchingLift(decoded, 13)
        assert excess(lift, rebuilt.encode(word)) == 2*history[-1][2]
        layouts.append((variant, frustrated, 4*len(lift.base), exact, history[-1][0]))
    large = []
    for side in (4, 7, 10):
        for variant in (0, 2):
            old, edges = grid(side, variant)
            m = len(old)
            g = 2*m+sum(v>0 for row in old for v in row)
            # The worst permissible row count suffices for a certificate on every actual layout.
            score, radius, word, past = planar_estimate(old, g, 4240*g)
            assert past[-1][1] <= variant*edges <= past[-1][2]
            assert radius < Fraction(1, 1<<22) and (past[0][3] > 0)
            large.append((side, variant, len(past), past[-1][4]))
    # Constant packets can occupy an arbitrarily nonplanar set of named triples.
    old, _ = grid(2, 0)
    reference = list(old)
    for scope in combinations(range(1, 9), 3):
        old.extend(tuple(v*s for v, s in zip(scope, signs)) for signs in product((-1,1), repeat=3))
    tables, base = grouped_tables(old)
    assert base == 56 and len(tables) == len(grouped_tables(reference)[0])
    g = 2*len(old)+sum(v>0 for row in old for v in row)
    score, radius, word, past = planar_estimate(old, g, 4240*g)
    assert past[-1][1] <= 56 <= past[-1][2] and radius < Fraction(1, 1<<22)
    print("Actual numbered planar controls (baseline copies, frustration, signed rows, minimum, period):", layouts)
    print("Growing grid (side, baseline copies, passes, peak variables):", large)
    print("Constant ternary scopes removed before planar recovery:", base)
    print("Nonconstant clique inputs (old size, mixed, old clauses, optimum):", unary_cliques())


if __name__ == "__main__":
    main()
