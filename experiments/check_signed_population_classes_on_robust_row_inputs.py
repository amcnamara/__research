"""Check signed symmetry discovery, endpoint loss, population grids and numbered native readouts."""

from fractions import Fraction
from itertools import chain, combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from native_reprint_of_robust_matching_losses import excess, raw_parity_rows, reprinted_clauses
from positive_wire_contraction_for_the_robust_row_mean import registered_parities, registered_source_rows
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import (
    clause_types, estimate_numbered, loss, pinned_probability, recognize, solve,
)


def corner(sites, bits, mask=0):
    return tuple(-v if b ^ (mask >> (v-1) & 1) else v for v, b in zip(sites, bits, strict=True))


def truth(clauses):
    sites = sorted({abs(v) for c in clauses for v in c})
    words = [dict(zip(sites, bits)) for bits in product((0, 1), repeat=len(sites))]
    return sites, words, [loss(clauses, w) for w in words]


def symmetry_controls():
    rng = Random(615044)
    trials = masks = scores = 0
    for n in range(3, 8):
        names = tuple(range(1, n+1))
        triples = list(combinations(names, 3))
        for case in range(7):
            if case < 3:
                allowed = ({0, 3}, {0, 1, 3}, {0})[case]
                mask = rng.randrange(1 << n)
                src = [corner(t, bits, mask) for t in triples for bits in product((0, 1), repeat=3)
                       if sum(bits) in allowed]
            else:
                src = [corner(rng.choice(triples), [rng.randrange(2) for _ in range(3)]) for _ in range(3*n)]
            sites, words, values = truth(src)
            model = recognize(src)
            assert not model.error
            for i, j in combinations(sites, 2):
                for flip in (0, 1):
                    legal = True
                    for w, cost in zip(words, values, strict=True):
                        moved = {**w, i: w[j] ^ flip, j: w[i] ^ flip}
                        if loss(src, moved) != cost:
                            legal = False
                            break
                    c = model.index[i]
                    predicted = c == model.index[j] and (c in model.parity or flip == model.gauge[i] ^ model.gauge[j])
                    assert legal == predicted
                    masks += 1
            full = solve(src)
            endpoints = solve(src, perfect=True)
            assert full.lower == full.upper == min(values) == loss(src, full.word)
            assert endpoints.lower <= min(values) <= endpoints.upper <= 10*min(values)
            assert (endpoints.upper == 0) == (min(values) == 0)
            scores += len(words)
            trials += 1
    parity = [corner((1, 2, 3), b) for b in product((0, 1), repeat=3) if sum(b) % 2]
    p = solve(parity)
    assert p.classes.members == ((1, 2, 3),) and p.classes.parity == {0} and p.peak == 2
    free = [corner(t, b) for t in combinations(range(1, 7), 3) for b in product((0, 1), repeat=3)]
    p = solve(free)
    assert p.classes.parity == {0} and p.peak == 1 and p.lower == p.upper == 20
    # The four-site NAE source is satisfiable only at population two. At five, the ratio is ten.
    for n, old, endpoint in ((4, 0, 4), (5, 1, 10), (6, 2, 20)):
        src = [corner(t, (b,)*3) for t in combinations(range(1, n+1), 3) for b in (0, 1)]
        assert solve(src).upper == old and loss(src, {j: 0 for j in range(1, n+1)}) == endpoint
        assert solve(src, perfect=True).upper == (0 if n == 4 else endpoint)
    return trials, masks, scores


def interpolation_controls():
    differences = ratios = comparisons = 0
    for size in range(3, 49):
        for r in (1, 2, 3):
            for k in range(r+1):
                table = [pinned_probability(size, h, r-k, k, False) for h in range(size+1)]
                for a, b, c in zip(table, table[1:], table[2:]):
                    assert c-2*b+a <= Fraction(2*comb(r, 2), size*(size-1))
                    differences += 1
                for mesh in (1, 3, 7):
                    grid = sorted({j*size//mesh for j in range(mesh+1)})
                    for lo, hi in zip(grid, grid[1:]):
                        for h in range(lo, hi+1):
                            lifted = ((hi-h)*table[lo]+(h-lo)*table[hi])/(hi-lo)
                            assert lifted-table[h] <= Fraction(comb(r, 2)*(h-lo)*(hi-h), size*(size-1))
                            comparisons += 1
                if size >= 5 and k == r:
                    for h, p in enumerate(table):
                        q = Fraction(comb(h, 3), comb(h, 3)+comb(size-h, 3))
                        assert q <= (2, 5, 10)[r-1]*p
                        ratios += 1
    mesh_gaps = []
    for mesh in (3, 5, 9, 15):
        n = 2*mesh
        src = [corner((i, j, n+1), (d, d, b)) for i, j in combinations(range(1, n+1), 2)
               for d, b in product((0, 1), repeat=2)]
        exact, gridded = solve(src), solve(src, mesh=mesh)
        assert gridded.upper-exact.upper == 1 and gridded.lower <= exact.upper
        mesh_gaps.append((mesh, len(src), exact.upper, gridded.upper))
    return differences, comparisons, ratios, mesh_gaps


def rigid_tree(n):
    edges = []
    first = 2
    for length in (1, 2, n-4):
        head = 1
        for end in range(first, first+length):
            edges.append(tuple(sorted((head, end))))
            head = end
        first += length
    assert first == n+1 and len(edges) == n-1
    return set(edges)


def rigid_source(n, no, mask):
    points = range(1, n+1)
    allowed = {0, 1, 3} if no else {0}
    bulk = [bits for bits in product((0, 1), repeat=3) if sum(bits) in allowed]
    rows = [corner(t, bits, mask) for t in combinations(points, 3) for bits in bulk]
    tree = rigid_tree(n)
    for i, j in combinations(points, 2):
        marker = n+1+int((i, j) in tree)
        for bit in (0, 1):
            rows.append(corner((i, j, marker), (0, 0, bit), mask))
    rows.append(corner((n+1, n+2, n+3), (0, 0, 0), mask))
    return rows


def rigid_formula_value(n, h, no):
    primary = comb(n, 3)-comb(h, 2)*(n-h) if no else comb(n-h, 3)
    return primary+comb(n-h, 2)


def rigid_controls():
    records = []
    for n in (7, 12, 24, 32):
        for no in (False, True):
            mask = Random(n*67+no).getrandbits(n+3)
            formula = rigid_source(n, no, mask)
            solved = solve(formula)
            target = min(rigid_formula_value(n, h, no) for h in range(n+1))
            assert solved.lower == solved.upper == target and len(set(formula)) == len(formula)
            assert set(solved.classes.members) == {tuple(range(1, n+1)), tuple(range(n+1, n+4))}
            assert len(clause_types(formula, solved.classes)) <= 8
            assert not no or n < 32 or 32*target >= 3*len(formula)
            if n <= 12:
                assert (solve(formula, perfect=True).upper == 0) == (not no)
            records.append((n, no, len(formula), target, solved.peak))
    return records


def near_controls():
    n = 7
    original = rigid_source(n, True, 107)
    records = []
    for flip in (0, 3, 6):
        damage = corner((1, 2, 6), [int(flip >> i & 1) for i in range(3)])
        rows = 8*original + [damage]
        sol = solve(rows, unit=8)
        endpoints = solve(rows, unit=8, perfect=True)
        # Repeating an integral loss eight times leaves all minimizers among the old ones.
        sites, words, costs = truth(original)
        exact = min(8*v+loss([damage], w) for w, v in zip(words, costs))
        assert sol.classes.error > 0 and len(sol.classes.members) < len(recognize(rows).members)
        assert sol.lower <= exact <= sol.upper <= sol.average_loss <= exact+sol.classes.error
        assert endpoints.lower <= exact and endpoints.upper <= 10*(exact+sol.classes.error)
        records.append((flip, str(sol.classes.error), exact, sol.lower, sol.upper))
    return records


def blow_up(source, copies):
    return [tuple((1 if lit > 0 else -1)*(copies*(abs(lit)-1)+j+1) for lit, j in zip(row, labels))
            for row in source for labels in product(range(copies), repeat=3)]


def clone_controls():
    count = 0
    for nlogical in (4, 8, 20):
        base = [((i+1), -(i+2), i+3) for i in range(nlogical-2)]
        base += [corner((1, 2, 3), b) for b in product((0, 1), repeat=3)]
        old = solve(base)
        expanded = blow_up(base, 5)
        new = solve(expanded)
        assert old.lower == old.upper == 1
        assert new.lower == new.upper == 125
        assert all(len(c) >= 5 for c in new.classes.members)
        count += len(expanded)
    return count


def literal_controls():
    checked_rows = physical = 0
    for src in ([(-3, -1, -2)], [(-1, 2, 3), (3, 1, 2)],
                [corner((1, 2, 3), b) for b in product((0, 1), repeat=3)]):
        lift = RobustMatchingLift(src, 13)
        center, radius, parsed, cert = estimate_numbered(raw_parity_rows(lift))
        assert radius < Fraction(1, 1 << 22)
        assert cert.lower == cert.upper == min(truth(src)[2])
        rebuilt = RobustMatchingLift(parsed, 13)
        assert excess(lift, rebuilt.encode(cert.word)) == 2*cert.upper
        assert center-radius == Fraction(4*len(lift.gates)+2*cert.lower, 4*len(lift.base))
        checked_rows += 4*len(lift.base)
        if len(src) == 1:
            ordinary = tuple(reprinted_clauses(lift))
            for decorated in (False, True):
                _, _, blocks = print_native(ordinary, decorated)
                parities = registered_parities(registered_source_rows(chain.from_iterable(blocks), decorated))
                p, r, decoded, answer = estimate_numbered(parities)
                assert (p, r, decoded, answer.word) == (center, radius, parsed, cert.word)
                physical += sum(map(len, blocks))
                del blocks
    return checked_rows, physical


if __name__ == "__main__":
    print("Truth tables, signed swaps and words", symmetry_controls())
    print("Discrete curvatures, interpolants, endpoint ratios and sharp grids", interpolation_controls())
    print("Rigid instances as (sites, NO, clauses, optimum, peak table size)", rigid_controls())
    print("Rounded symmetry certificates", near_controls())
    print("Cloned rows with growing logical graphs", clone_controls())
    print("Recovered parity rows and microscopic clauses", literal_controls())
