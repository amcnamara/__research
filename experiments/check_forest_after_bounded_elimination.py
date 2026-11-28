"""Literal old-clause checks for exact elimination followed by a greedy incidence forest."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from anchored_independent_center_trap import zero_gauge
from forest_after_bounded_elimination import ReducedForest, component_witness, protected_cells, square_links
from sampling_a_forest_after_literal_contraction import (
    BITS, Quotient, degree_four_presentation, lift_to_printed, lifted_word, paired_cells,
)
from sampling_a_random_clause_forest import greedy_forest, padded_image
from two_block_raw_spin_search import loss


def site_count(rows):
    return max(abs(v) for row in rows for v in row)


def elimination_checks(rng):
    fixtures = [[(i, j, k) for i, j, k in product((1, -1), (2, -2), (3, -3))],
                [(1, 2), (-1, -2), (1, 2, 3), (3,), (3,), (-3,), (2, 4, 5)],
                [(1, 2, 3), (-1, 4, 5), (2, 3, 5), (-2, 3, 4)]]
    for _ in range(40):
        rows = []
        for _ in range(rng.randrange(6, 20)):
            scope = rng.sample(range(1, 7), 3)
            row = tuple(v*rng.choice((-1, 1)) for v in scope)
            rows.extend([row]*rng.randrange(1, 4))
        fixtures.append(rows)
    checked = 0
    for rows in fixtures:
        reduced = ReducedForest(site_count(rows), rows)
        minima = {}
        for word in product(BITS, repeat=reduced.sites):
            key = tuple(word[v-1] for v in reduced.remaining)
            score = loss(lifted_word(word, reduced.mapping), rows)
            minima[key] = min(minima.get(key, score), score)
        for word in product(BITS, repeat=reduced.sites):
            expected = minima[tuple(word[v-1] for v in reduced.remaining)]
            direct = reduced.offset+sum(c[tuple(word[i-1] for i in s)] for s, c in reduced.costs.items())
            assert expected == direct == loss(reduced.reconstruct(word), rows)
            checked += 1
    old_orders = 0
    for k, d, f in ((3, 2, 1), (3, 6, 3), (3, 40, 3), (5, 40, 3), (3, 512, 3)):
        rows, cells = paired_cells(k, petals=d, fields=f)
        if d == 512:
            rows = degree_four_presentation(rows)
        base = Quotient(site_count(rows), rows)
        switches = [base.mapping[v-1] for cell in cells for v in cell[4]]
        original = list(range(1, base.sites+1))
        orders = [original, switches+sorted(set(original)-set(switches))]
        for _ in range(4 if d < 41 else 1):
            orders.append(rng.sample(original, len(original)))
        image = padded_image(rows)
        for order in orders:
            q = ReducedForest(site_count(rows), rows, order)
            assert not q.scopes and not q.offset and not q.remaining
            full = q.reconstruct([rng.randrange(2) for _ in original])
            assert loss(full, rows) == loss(lift_to_printed(full, image, rng), image[0]) == 0
            old_orders += 1
    return checked, old_orders


def local_checks():
    root_counts = []
    inner_rows = ((-1, 2, -3), (-1, 3, -4), (-1, 4, -2), (2, 3, 4))
    for order in permutations(range(4)):
        j, = greedy_forest(inner_rows, order)
        for hub in BITS:
            counts = [sum(loss((u, *rest), [inner_rows[j]]) == 0 and (not hub or u)
                          for rest in product(BITS, repeat=3)) for u in BITS]
            assert sum(counts) == (14 if not hub else (7 if j == 3 else 6))
        root_counts.append(j)
    assert set(root_counts) == set(range(4))
    # Both signs can keep distinct switches. The partition clauses may themselves be absent.
    ratio = F(1, 2**10)
    p = 1/(1+7*((1+ratio)**3-1))
    tested = 0
    words = list(product(BITS, repeat=6))
    for plus, minus in product(range(-1, 6), repeat=2):
        if plus >= 0 and plus == minus:
            continue
        for mask in range(4):
            allowed = [c for c in words if all(not (mask >> j & 1) or any(c[3*j:3*j+3]) for j in range(2))]
            weight = {}
            for a, left, right in product(BITS, repeat=3):
                weight[a, left, right] = sum(
                    (plus < 0 or a or left or c[plus]) and (minus < 0 or a or right or not c[minus])
                    for c in allowed)
            assert 7*weight[0, 0, 0] >= len(allowed)
            for allow_one in BITS:
                total = sum(ways*ratio**sum(hubs) for hubs, ways in weight.items() if allow_one or not hubs[0])
                assert F(weight[0, 0, 0])/total >= p
                tested += 1
    assert p == F(1073741824, 1095783431)
    assert F(13576, 32*768) < F(9, 16) and 16**9*(1-15*p/16)**16 < F(2, 5)**16
    assert F(22894, 32*768) < F(14, 15) and 4**14*(1-3*p/4)**15 < F(97, 100)**15
    assert 768*p-F(22894, 32) > 37
    assert F(4, 3)**425*F(15, 16)**2400 < F(2, 5)
    assert F(4, 3)**716*F(15, 16)**3900 < F(97, 100)
    rows = [(1, 2, i) for i in (4, 5, 6)]+[(1, 3, -i) for i in (4, 5, 6)]+[(4, 5, 6)]
    for a, left, right in product(BITS, repeat=3):
        best = min(loss((a, left, right, *c), rows) for c in product(BITS, repeat=3))
        assert best == (1-a)*(1-right)*(3-2*left)
    return len(root_counts), tested


def signed_relabel(rows, rng):
    n = site_count(rows)
    names = [v*rng.choice((-1, 1)) for v in rng.sample(range(1, n+1), n)]
    result = [tuple((1 if v > 0 else -1)*names[abs(v)-1] for v in rng.sample(row, len(row)))
              for row in rows]
    rng.shuffle(result)
    return result


def core_checks(rng):
    draws = row_scores = reconstructed = 0
    for k, side, bounded in ((3, 0, False), (3, 0, True), (9, 3, True), (16, 4, True)):
        d, r = 768, 10
        links = square_links(side) if side else [(j, (j+1) % k) for j in range(k)]
        simple, cells = protected_cells(k, d, r, links)
        rows = degree_four_presentation(simple) if bounded else simple
        degree = Counter(abs(v) for row in rows for v in row)
        literals = {v for row in rows for v in row}
        assert max(degree.values()) == (4 if bounded else 2*d+r+2)
        assert all(-v in literals for v in literals)
        q = ReducedForest(max(degree), rows)
        assert not q.history and not q.offset and min(map(len, q.incident.values())) == 3
        assert q.costs == ReducedForest(site_count(simple), simple).costs
        assert len(q.scopes) == (7*d//3+15*r)*k+len(links)
        e = len(links)
        h = sum((x+1)//2 for x in Counter(v for edge in links for v in edge).values())
        new_arcs = (2*d+3*r//2)*k+h if bounded else 0
        count = (49*d//3+102*r)*k+6*(e+new_arcs)
        image = padded_image(rows)
        assert len(image[0]) == len(set(image[0])) == count <= (22894 if bounded else 13576)*k
        assert all(len(set(map(abs, row))) == 3 for row in image[0])
        assert max(Counter(abs(v) for row in image[0] for v in row).values()) == 6
        assert sum(i//2 for i in degree.values()) >= (3900 if bounded else 2400)*k
        witness = component_witness(q)
        assert loss(witness, rows) == loss(lift_to_printed(witness, image, rng), image[0]) == 0
        reconstructed += 1
        gauge = gauged = None
        if k == 3:
            gauge, gauged, _, _ = zero_gauge(image[0])
        for _ in range(3 if k == 3 else 2):
            order = rng.sample(range(len(q.scopes)), len(q.scopes))
            kept, law = q.law(order)
            selected = {q.scopes[j] for j in kept}
            for a, left, right, switches in cells:
                pos = {c for c in switches if (a, left, c) in selected}
                neg = {c for c in switches if (a, right, c) in selected}
                assert len(pos) <= 1 and len(neg) <= 1 and not (pos & neg)
            bridges = {tuple(sorted(map(abs, row))) for row in simple if len(row) == 2 and row[1] > 0}
            assert len(bridges) == 3*r*k and bridges <= selected
            source = q.reconstruct(law.sample(rng))
            hubs_zero = sum(not any(source[v-1] for v in cell[:3]) for cell in cells)
            native = lift_to_printed(source, image, rng)
            failed = loss(native, image[0])
            assert failed == loss(source, rows) >= d*hubs_zero
            if gauge is not None:
                assert loss(tuple(b ^ gauge[i] for i, b in enumerate(native, 1)), gauged) == failed
            row_scores += count
            draws += 1
        print(f'{k} cells, degree {max(degree.values())}, {count} proper clauses, last native loss {failed}.')
    for _ in range(12):
        rows, _ = protected_cells(4, 6, 3, square_links(2))
        rows = signed_relabel(degree_four_presentation(rows), rng)
        q = ReducedForest(site_count(rows), rows)
        assert not q.history and loss(component_witness(q), rows) == 0
        reconstructed += 1
    return draws, row_scores, reconstructed


if __name__ == '__main__':
    rng = Random(615702)
    minima, previous = elimination_checks(rng)
    print(f'{minima} exact conditional minima and {previous} perfect reconstructions of the earlier cells.')
    root, pairs = local_checks()
    print(f'{root} gadget orders, {pairs} complete conditional hub tables and all eight joint switch minima.')
    draws, native_rows, recovered = core_checks(rng)
    print(f'{draws} full forest draws scored on {native_rows} native rows and {recovered} component witnesses.')
