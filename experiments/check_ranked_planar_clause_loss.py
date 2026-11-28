"""Compare marked planar sums, joined native histograms and conditioned word draws with independent counts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_planar_cold_clause_partition import field_rows, grid, grid_rows, pair_rows, transfer
from planar_cold_clause_partition import COLD, PlanarClauseLoss, planar_cold_certificate
from planar_grid_with_private_xor_cycle import grid_cycle_rows, private_histogram
from ranked_planar_clause_loss import RankedClauseLoss
from semilinear_shift_grouping import xor_clauses


def words(names):
    for bits in product((0, 1), repeat=len(names)):
        yield dict(zip(names, bits))


def bit(word, scope):
    return sum(word.get(v, 0) for v in scope) % 2


def matches(model, word, left, right):
    return (all(bit(word, model.planar.edges[j]) == value for j, value in left.items())
            and all(bit(word, model.scopes[j]) == value for j, value in right.items())
            and all(bit(word, model.scopes[j]) == value for j, value in model.site_pins.items()))


def marked_controls(rng):
    pair = pair_rows(1, 2, (0, 1), 7)+pair_rows(3, 4, (1, 0), 7)
    tested = zeros = 0
    for rows, fixed in ((pair, {}), (pair, {1: 1}), (pair+tuple(field_rows(4, 5, 6)), {}),
                        (tuple(xor_clauses((1, 2, 3), 1)), {1: 0})):
        model = PlanarClauseLoss(rows, range(1, 8), fixed=fixed)
        atoms = [x for x in words(model.variables) if fixed.items() <= x.items()]
        for trial in range(6):
            selected = rng.sample(range(len(model.edges)), min(trial, len(model.edges)))
            pins = {e: rng.randrange(2) for e in selected}
            scores = [(x, 8*direct_loss(rows, x)) for x in atoms if
                      all(bit(x, model.edges[e]) == b for e, b in pins.items())]
            for mask in range(1 << len(model.variables)):
                scope = [v for i, v in enumerate(model.variables) if mask >> i & 1]
                expected = Counter()
                for x, score in scores:
                    expected[score] += 1-2*bit(x, scope)
                expected = {k: n for k, n in expected.items() if n}
                assert model.marked_eighths(scope, pins) == expected
                tested += 1
                zeros += int(not expected)
    return tested, zeros


def joined_controls(rng):
    dense = tuple(row for scope in combinations(range(1, 6), 3) for row in sorted(xor_clauses(scope, 1)))
    fields = tuple(row for v in range(1, 6) for row in field_rows(v, 6, 7))
    cases = [((), tuple(range(1, 4)), (), {}),
             (dense+fields, tuple(range(1, 8)), tuple(combinations(range(1, 6), 3)), {}),
             (dense+fields, tuple(range(1, 8)), tuple(combinations(range(1, 6), 3)), {2: 0, 7: 1})]
    for _ in range(18):
        names = tuple(range(1, rng.randrange(4, 8)))
        rows = [tuple(v if rng.randrange(2) else -v for v in rng.sample(names, 3)) for _ in range(rng.randrange(1, 13))]
        deletion = tuple(planar_cold_certificate(rows, names).omitted_terms)
        fixed = {v: rng.randrange(2) for v in rng.sample(names, rng.randrange(3))}
        cases.append((rows, names, deletion, fixed))
    trials = draws = empty = cells = 0
    methods = Counter()
    for rows, names, omit, fixed in cases:
        model = RankedClauseLoss(rows, omit, names, fixed=fixed)
        methods["trellis" if model.trellis is not None else "enumeration"] += 1
        atoms = [(x, direct_loss(rows, x)) for x in words(names)]
        original = sum(COLD**k for x, k in atoms if fixed.items() <= x.items())
        assert model.partition() == original
        for trial in range(9):
            left = {j: rng.randrange(2) for j in rng.sample(sorted(model.planar_edges), min(len(model.planar_edges), trial % 4))}
            right = {j: rng.randrange(2) for j in rng.sample(range(len(model.scopes)), min(len(model.scopes), trial % 5))}
            expected = Counter(k for x, k in atoms if matches(model, x, left, right))
            counts = model.histogram(left, right)
            assert counts == dict(expected)
            eta = (COLD, Fraction(2, 3), Fraction(1), Fraction(0))[trial % 4]
            cut = min(expected) if trial % 2 and expected else None
            allowed = sum(n*eta**k for k, n in expected.items() if cut is None or k <= cut)
            assert model.partition(eta, max_loss=cut, planar_pins=left, residual_pins=right) == allowed
            if allowed:
                word = model.draw(eta, rng, max_loss=cut, planar_pins=left, residual_pins=right)
                k = direct_loss(rows, word)
                assert set(word) == set(names) and matches(model, word, left, right)
                assert k in expected and (cut is None or k <= cut) and eta**k
                draws += 1
            else:
                try:
                    model.draw(eta, rng, max_loss=cut, planar_pins=left, residual_pins=right)
                except ValueError as exc:
                    assert "empty" in str(exc)
                else:
                    raise AssertionError("zero conditional mass produced a draw")
                empty += 1
            cells += len(counts)
            trials += 1
    assert all(methods.values()) and len(methods) == 2
    return methods, trials, cells, draws, empty


def convolve(a, b):
    result = Counter()
    for i, x in a.items():
        for j, y in b.items():
            result[i+j] += x*y
    return result


def circuit_grid(side, no, gauge=None):
    rows, core, cycle = grid_cycle_rows(side, no)
    clauses = list(rows)
    groups = [tuple(sorted(s)) for s in cycle]
    next_site = 1+max(v for scope in groups for v in scope)
    for _, z, _ in cycle:
        p, q, r, t, v = range(next_site, next_site+5)
        next_site += 5
        for j, triple in enumerate(((z, p, q), (z, r, t), (v, p, r), (v, q, t))):
            groups.append(tuple(sorted(triple)))
            clauses.extend(sorted(xor_clauses(triple, int(not no or j != 3))))
    if gauge:
        clauses = [tuple(-v if gauge.get(abs(v), 0) else v for v in row) for row in clauses]
    return tuple(clauses), tuple(groups)


def independent_cycle_histogram(side, no):
    edges, _, _ = grid(side)
    n = (side+1)**2
    _, _, cycle = grid_cycle_rows(side, no)
    marked = {v for v, mult in Counter(a for a, _, _ in cycle).items() if mult % 2}
    grid_seen = Counter()
    for x in range(1 << n):
        disagreements = sum(((x >> (a-1)) ^ (x >> (b-1))) & 1 for a, b in edges)
        shared = sum((x >> (v-1)) & 1 for v in marked) % 2
        grid_seen[(len(edges)*no+(1 if no else 3)*disagreements, shared)] += 1
    expected = Counter()
    for (a, shared), count in grid_seen.items():
        for b, multiplicity in private_histogram(len(edges), shared).items():
            expected[a+b] += (count*multiplicity) << (6*len(edges))
    return expected


def circuit_controls(rng):
    archive = []
    for side in (2, 3):
        e = 2*side*(side+1)
        for no in (False, True):
            rows, _, cycle = grid_cycle_rows(side, no)
            simple = RankedClauseLoss(rows, (tuple(sorted(s)) for s in cycle))
            expected = independent_cycle_histogram(side, no)
            assert simple.histogram() == dict(expected)
            augmented, groups = circuit_grid(side, no)
            names = {abs(v) for clause in augmented for v in clause}
            gauge = {v: rng.randrange(2) for v in names}
            signed, groups = circuit_grid(side, no, gauge)
            lookup = {s: i for i, s in enumerate(sorted(groups))}
            model = RankedClauseLoss(signed, groups, residual_order=[lookup[s] for s in groups])
            assert model.residual_width == 1 and model.trellis is not None
            assert model.common_rank == simple.common_rank
            assert model.residual_rank == simple.residual_rank+3*e
            local = {j: 4*comb(4, j) for j in range(int(no), 5, 2)}
            for _ in range(e):
                expected = convolve(expected, local)
            counts = model.histogram()
            assert counts == dict(expected) and sum(counts.values()) == 1 << len(names)
            assert len(signed) == 32*e and min(counts) == int(no)*2*e
            assert model.planar.omitted_bound == 20*e and len(model.scopes)-model.residual_rank >= e
            assert max(Counter(abs(v) for row in signed for v in row).values()) <= 64
            assert all(len({abs(v) for v in row}) == 3 for row in signed)
            if not no:
                yes_scopes = [tuple(sorted(map(abs, row))) for row in signed]
            else:
                assert yes_scopes == [tuple(sorted(map(abs, row))) for row in signed]
            if side == 2:
                sample = model.draw(Fraction(1), rng, max_loss=min(counts))
                assert direct_loss(signed, sample) == min(counts)
            actual = sum(n*COLD**j for j, n in counts.items())
            center = model.planar.retained_cold_mass()
            assert actual > (1 << (6*len(signed)))*center
            local_cost = Fraction(8)*sum(comb(4,j)*COLD**(2*j) for j in local)
            local_cost /= sum(comb(4,j)*COLD**j for j in local)**2
            assert local_cost > (Fraction(19, 10) if no else 7)
            archive.append((side, int(no), model.common_rank, model.residual_rank, len(model.scopes)-model.residual_rank,
                            model.residual_width, len(counts), min(counts)))
    return archive


def rare_grid_pins(rng):
    reported = []
    for no in (False, True):
        rows, core, cycle = grid_cycle_rows(3, no)
        model = RankedClauseLoss(rows, (tuple(sorted(s)) for s in cycle))
        mark = next(v for v, multiplicity in Counter(s[0] for s in cycle).items() if multiplicity % 2)
        grid_word = {v: int(v != mark) for v in model.names}
        left = {j: bit(grid_word, model.planar.edges[j]) for j in model.planar_edges}
        a = direct_loss(core, grid_word)
        e = len(cycle)
        right = {j: 1 for j in range(e-4)}
        expected = {a+j: (1 << (6*e+2))*comb(4, j) for j in (1, 3)}
        assert model.histogram(left, right) == expected
        assert model.histogram(left, dict.fromkeys(range(e), 1)) == {}
        x = model.draw(COLD, rng, planar_pins=left, residual_pins=right)
        assert matches(model, x, left, right) and direct_loss(rows, x) in expected
        reported.append((a, min(expected), max(expected)))
    return reported


def local_marginals():
    cells = 0
    for z, no in product((0, 1), repeat=2):
        classes = {}
        for word in product((0, 1), repeat=5):
            p, q, r, t, v = word
            syndromes = (z^p^q, z^r^t, v^p^r, v^q^t)
            failures = tuple(y ^ int(not no or j != 3) for j, y in enumerate(syndromes))
            classes.setdefault(failures, []).append(word)
        assert len(classes) == 8
        for failures, fillings in classes.items():
            assert sum(failures) % 2 == no and len(fillings) == 4
            assert all(sum(x[j] for x in fillings) == 2 for j in range(5))
            cells += 1
    return cells


def repeated_controls(rng):
    core = grid_rows(2, False, False)
    e = 12
    start = max(abs(v) for row in core for v in row)+1
    scope = (1, start, start+1)
    result = []
    for no in (False, True):
        rows = grid_rows(2, no, False)+tuple(sorted(xor_clauses(scope, 1)))*e
        model = RankedClauseLoss(rows, [scope])
        expected = convolve(transfer(2, no, False), {0: 2, e: 2})
        assert model.histogram() == dict(expected) and model.residual_rank == 1
        assert model.partition() > (1 << (6*len(rows)))*model.planar.retained_cold_mass()
        x = model.draw(COLD, rng)
        assert len(x) == len(model.names) and direct_loss(rows, x) in expected
        result.append((len(rows), model.planar.omitted_bound, len(expected)))
    return result


def main():
    rng = Random(729086)
    print("Signed pinned planar histograms and exact zeros", marked_controls(rng), flush=True)
    print("Residual methods, pinned tables, entries, full draws and empty supports", joined_controls(rng), flush=True)
    print("Rank-one high-reuse full histograms", repeated_controls(rng), flush=True)
    print("Four-fill circuit cells with five exact fair marginals", local_marginals(), flush=True)
    print("Pinned odd-mark cycle draws (core loss, first and last possible native loss)", rare_grid_pins(rng), flush=True)
    print("Circuit grids (side, NO, common rank, residual rank, nullity, width, entries, minimum)",
          circuit_controls(rng), flush=True)


if __name__ == "__main__":
    main()
