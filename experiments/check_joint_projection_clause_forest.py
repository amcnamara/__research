"""Score forests of jointly projected ternary tests on coherent printed occurrence copies."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from anchored_independent_center_trap import zero_gauge
from check_forest_after_bounded_elimination import signed_relabel, site_count
from forest_after_bounded_elimination import ReducedForest, protected_cells, square_links
from joint_projection_clause_forest import ProjectedForest, merge_zero_tests, minimal_clauses
from sampling_a_forest_after_literal_contraction import degree_four_presentation, lift_to_printed
from sampling_a_random_clause_forest import padded_image
from two_block_raw_spin_search import loss


def joint_cells(k, petals=32, weight=256, common_fields=16, tip_fields=6, links=None):
    rows, cells = [], []
    next_site = 1
    for _ in range(k):
        a, b = next_site, next_site+1
        next_site += 2
        tips, witnesses = [], []
        for _ in range(petals):
            z, d, e = range(next_site, next_site+3)
            next_site += 3
            tips.append(z)
            # Interleaving makes even the degree-four presentation have distinct work rows.
            for _ in range(weight):
                rows.extend([(a, b, d), (-d, z)])
            rows.extend([(-d, e), (-e, z), (-e, z, a)])
        for hub in (a, b, *tips):
            for _ in range(common_fields if hub in (a, b) else tip_fields):
                y = next_site
                next_site += 1
                witnesses.append(y)
                rows.append((-hub, y))
        for y, other in zip(witnesses, witnesses[1:]+witnesses[:1]):
            r = next_site
            next_site += 1
            rows.extend([(y, r), (other, r), (-y, -other, -r)])
        cells.append((a, b, tips, witnesses))
    if links is None:
        links = [(i, (i+1) % k) for i in range(k)]
    rows.extend((-cells[j][0], -cells[i][0]) for i, j in links)
    return rows, cells


def local_minima():
    checked = 0
    for weight in (1, 2, 5, 256):
        rows = [(1, 2, 4), (-4, 3)]*weight + [(-4, 5), (-5, 3), (-5, 3, 1)]
        for boundary in product((0, 1), repeat=3):
            values = {body: loss(boundary+body, rows) for body in product((0, 1), repeat=2)}
            best = min(values.values())
            assert best == weight*(not any(boundary))
            multiplicity = sum(c == best for c in values.values())
            assert multiplicity == (3 if (boundary[0] or boundary[1]) and boundary[2] else 1)
            if best:
                assert [w for w, c in values.items() if c == best] == [(0, 0)]
            checked += len(values)
    for first, second in product((0, 1), repeat=2):
        nand = [(1, 3), (2, 3), (-1, -2, -3)]
        assert [u for u in (0, 1) if loss((first, second, u), nand) == 0] == [1-(first & second)]
    return checked


def projection_checks():
    # Test every ternary relation, including the empty and universal relations.
    for mask in range(256):
        scope = (1, 2, 3)
        zeros = {w for j, w in enumerate(product((0, 1), repeat=3)) if mask >> j & 1}
        rows = minimal_clauses(scope, zeros)
        assert all((loss(w, rows) == 0) == (w in zeros) for w in product((0, 1), repeat=3))
    words = list(product((0, 1), repeat=3))
    tests = [((1, 2, 3), {w: int(w[0] and w[1]) for w in words}),
             ((1, 2), {w: int(w[0] and not w[1]) for w in product((0, 1), repeat=2)})]
    assert merge_zero_tests(tests) == {(1,): {(0,)}}
    params = F(1, 2**16)
    p = F(31, 32)*F(64, 65)/(1 + 65*(2*params+params**2))
    assert p == F(266287972352, 279726657665) > F(19, 20)
    weighted = F(31, 32)*F(64, 65)/(1 + 65*(F(67, 65)**32)*(2*params+params**2))
    assert weighted > F(189, 200) and 2**23*F(211, 400)**25 < F(999, 1000)**25
    assert F(240792, 32*32*256) < F(23, 25)
    assert 2**23*F(21, 40)**25 < F(199, 200)**25
    return p


def check_binary_control(rng):
    restored = 0
    for signed in (False, True):
        rows, _ = protected_cells(4, switches=6, branches=3, links=square_links(2))
        if signed:
            rows = signed_relabel(degree_four_presentation(rows), rng)
        model = ProjectedForest(ReducedForest(site_count(rows), rows))
        assert all(len(s) <= 2 for s in model.scopes)
        for word in (model.draw(rng), model.renamable_horn_witness()):
            assert word is not None and not loss(word, rows)
            restored += 1
    return restored


def small_forests():
    # Exhaust all orders of three distinct projected tests sharing their hub pair.
    q = F(1, 4)
    total = 0
    for retained in range(3):
        for exterior in (0, 1):
            words = list(product((0, 1), repeat=5))
            weights = [q**(4*sum(w[:2])+sum(w[2:])) *
                       (not exterior or not w[0]) * bool(w[0] or w[1] or w[2+retained]) for w in words]
            mean = sum(weight*sum(not (w[0] or w[1] or z) for z in w[2:])
                       for weight, w in zip(weights, words))/(3*sum(weights))
            floor = F(2, 3)/(1+q)/(1+(2*q**4+q**8)*(1+q)/q)
            assert mean >= floor
            total += len(words)
    sites, rows = 6, [(1, 2, 3), (1, 2, 4), (1, 2, 5), (-1, 6)]
    from sampling_a_random_clause_forest import ForestLaw, greedy_forest
    for order in permutations(range(4)):
        keep = greedy_forest(rows, order)
        assert 3 in keep and len(keep) == 2
        law = ForestLaw(sites, [rows[j] for j in keep])
        assert sum(law.draw_probability(w) for w in product((0, 1), repeat=sites)) == 1
        total += 1 << sites
    return total


def printed_checks(rng):
    draws = printed_rows = 0
    tests = [(3, 4, 3, 4, 3, False, False), (4, 4, 5, 4, 3, True, True),
             (9, 5, 6, 5, 3, True, True), (3, 32, 256, 16, 6, True, False)]
    for k, degree, weight, common, field, bounded, signed in tests:
        side = 2 if k == 4 else 3 if k == 9 else 0
        links = square_links(side) if side else [(i, (i+1) % k) for i in range(k)]
        core, cells = joint_cells(k, degree, weight, common, field, links)
        rows = degree_four_presentation(core) if bounded else core
        if signed:
            rows = signed_relabel(rows, rng)
        occurrence = Counter(abs(v) for row in rows for v in row)
        assert not bounded or (max(occurrence.values()) == 4 and len(set(rows)) == len(rows))
        reduced = ReducedForest(max(occurrence), rows)
        assert not reduced.history and not reduced.offset
        model = ProjectedForest(reduced)
        assert len([s for s in model.scopes if len(s) == 3]) == k*degree
        assert Counter(len(body) for body, _, _ in model.fillings) == {
            2: k*degree, 1: k*(2*common+degree*field)}
        source = model.renamable_horn_witness()
        assert source is not None and loss(source, rows) == 0
        image = padded_image(rows)
        assert not loss(lift_to_printed(source, image, rng), image[0])
        native_size = len(image[0])
        assert all(len(row) == 3 and len(set(map(abs, row))) == 3 for row in image[0])
        assert max(Counter(abs(v) for row in image[0] for v in row).values()) == 6
        if weight == 256:
            assert native_size == 240768*k + 6*(len(links)+k)
        gauge = gauged = None
        if signed:
            gauge, gauged, _, _ = zero_gauge(image[0])
        for _ in range(2):
            order = rng.sample(range(len(model.scopes)), len(model.scopes))
            keep, law = model.forest_law(order)
            triples = [model.scopes[j] for j in keep if len(model.scopes[j]) == 3]
            assert len(triples) == k
            hubs = law.sample(rng)
            word = model.restore(hubs)
            native = lift_to_printed(word, image, rng)
            failed = loss(native, image[0])
            assert failed == loss(word, rows) == model.cost(hubs)
            if not signed:
                zero_petals = sum(not (word[a-1] or word[b-1] or word[z-1])
                                  for a, b, tips, _ in cells for z in tips)
                assert failed >= weight*zero_petals
            if gauge is not None:
                assert loss(tuple(bit ^ gauge[j] for j, bit in enumerate(native, 1)), gauged) == failed
            printed_rows += native_size
            draws += 1
        print(f"{k} cells, {degree} projected petals, {native_size:,} printed clauses, last loss {failed:,}")
    return draws, printed_rows


if __name__ == "__main__":
    rng = Random(804151)
    print(f"{local_minima()} internal words at fixed boundaries and 256 exact zero-table clauses")
    print(f"Uniform lower bound on the conditional mean failed fraction {float(projection_checks()):.12f}")
    print(f"{check_binary_control(rng)} reconstructed binary-grid witnesses")
    print(f"{small_forests():,} finite forest and conditional probability controls")
    draws, count = printed_checks(rng)
    print(f"{draws} complete forest draws scored on {count:,} printed rows")
