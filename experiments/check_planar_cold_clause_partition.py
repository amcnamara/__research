"""Exact cold histograms, native samples, and square-cycle certificates in the surviving characters."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from neutral_pair_entropy_sat import compile_neutral_sat
from planar_cold_clause_partition import COLD, PlanarClauseLoss, characters, neutral_planar_odds, planar_cold_certificate


def pair_rows(a, b, false_bits, private):
    first, second = (-v if z else v for v, z in zip((a, b), false_bits))
    return ((first, second, private), (first, second, -private))


def field_rows(a, b, c):
    return [(a, sb*b, sc*c) for sb, sc in product((-1, 1), repeat=2)]


def grid(side):
    n = side+1
    def vertex(i, j):
        return 1+i*n+j
    edges = [(vertex(i, j), vertex(i, j+1)) for i in range(n) for j in range(side)]
    edges += [(vertex(i, j), vertex(i+1, j)) for j in range(n) for i in range(side)]
    faces = [(vertex(i, j), vertex(i, j+1), vertex(i+1, j+1), vertex(i+1, j))
             for i in range(side) for j in range(side)]
    rim = [vertex(i, j) for i in range(n) for j in range(n) if i in (0, side) or j in (0, side)]
    return tuple(edges), tuple(faces), tuple(rim)


def grid_rows(side, no, fields):
    edges, _, rim = grid(side)
    corners = ((0, 0), (0, 1), (1, 0), (1, 1), (0, 1), (1, 0)) if no else ((0, 1), (1, 0))*3
    fresh = (side+1)**2+1
    rows = []
    for a, b in edges:
        for z in corners:
            rows.extend(pair_rows(a, b, z, fresh))
            fresh += 1
    if fields:
        for a in rim:
            rows.extend(field_rows(a, fresh, fresh+1))
            fresh += 2
    return tuple(rows)


def transfer(side, no, fields):
    n = side+1
    edges, _, rim = grid(side)
    prev = {0: Counter({0: 1})}
    for i in range(n):
        layer = {x: Counter() for x in range(1 << n)}
        for x, out in layer.items():
            horizontal = ((x ^ (x >> 1)) & ((1 << side)-1)).bit_count()
            mask = (1 << n)-1 if i in (0, side) else (1 << side)+1
            boundary_cost = ((~x) & mask).bit_count() if fields else 0
            for y, hist in prev.items():
                differences = horizontal+((x ^ y).bit_count() if i else 0)
                shift = boundary_cost+(1 if no else 3)*differences
                for score, count in hist.items():
                    out[score+shift] += count
        prev = layer
    counts = sum(prev.values(), Counter())
    multiplicity = 1 << (6*len(edges)+2*len(rim)*int(fields))
    return {cost+int(no)*len(edges): count*multiplicity for cost, count in counts.items()}


def literal_controls(rng):
    cases = [
        ((), (3, 12), {}),
        (((7, 7, 7),), (7, 12), {}),
        (((1, -1, 2), (3, -3, -2)), (1, 2, 3, 4), {}),
        (((1, 2, 3), (-1, -2, -3)), (1, 2, 3, 4), {}),
        (((1, 2, 3),), (1, 2, 3, 4), {2: 1}),
        (pair_rows(1, 2, (0, 1), 7)+pair_rows(3, 4, (1, 0), 8), tuple(range(1, 9)), {}),
    ]
    for _ in range(16):
        rows = []
        for a, b in ((1, 2), (1, 3), (2, 3)):
            for _ in range(rng.randrange(3)):
                rows.extend(pair_rows(a, b, (rng.randrange(2), rng.randrange(2)), rng.choice((5, 6))))
        rows += field_rows(1 if rng.randrange(2) else -1, 5, 6)
        cases.append((tuple(rows), tuple(range(1, 7)), {3: rng.randrange(2)} if rng.randrange(2) else {}))
    pins_checked = masses = draws = atoms = 0
    for rows, names, fixed in cases:
        model = PlanarClauseLoss(rows, names, fixed=fixed)
        assignments = [(x, direct_loss(rows, x)) for z in product((0, 1), repeat=len(names))
                       if fixed.items() <= (x := dict(zip(names, z))).items()]
        for length in range(len(model.tree)+1):
            selected = [e for _, _, e in model.tree[:length]]
            for bits in product((0, 1), repeat=length):
                pins = dict(zip(selected, bits))
                expected = Counter(score for x, score in assignments if
                                   all((x.get(model.edges[e][0], 0) ^ x.get(model.edges[e][1], 0)) == b
                                       for e, b in pins.items()))
                assert model.histogram(pins) == dict(expected)
                for eta in (F(0), F(2, 5), COLD):
                    assert model.partition(eta, pins=pins) == sum(v*eta**k for k, v in expected.items())
                    masses += 1
                pins_checked += 1
        exact = Counter(score for _, score in assignments)
        assert model.cold_bounds() == (sum(v*COLD**k for k, v in exact.items()),)*3
        for eta, cut in ((COLD, None), (F(1), min(exact))):
            x = model.draw(eta, rng, max_loss=cut)
            assert set(x) == set(names) and fixed.items() <= x.items()
            assert cut is None or direct_loss(rows, x) <= cut
            draws += 1
        atoms += len(assignments)
    return len(cases), atoms, pins_checked, masses, draws


def grid_controls(rng):
    rows_seen = cases = words = count_cells = 0
    odds_bits = []
    for side in (1, 2, 3):
        edges, _, rim = grid(side)
        for fields in (False, True):
            source = [grid_rows(side, no, fields) for no in (False, True)]
            assert all(tuple(map(abs, a)) == tuple(map(abs, b)) for a, b in zip(*source, strict=True))
            gauge = {v: rng.randrange(2) for row in source[0] for v in map(abs, row)}
            for no, rows in enumerate(source):
                signed = [tuple(-v if gauge[abs(v)] else v for v in row) for row in rows]
                model = PlanarClauseLoss(signed)
                expected = transfer(side, no, fields)
                assert model.histogram() == expected
                assert min(expected) == no*len(edges)
                assert set(model.terms) == {tuple(sorted(e)) for e in edges} | ({(v,) for v in rim} if fields else set())
                for _ in range(16):
                    x = {v: rng.randrange(2) for v in model.variables}
                    old = {v: x[v] ^ b for v, b in gauge.items()}
                    diff = sum(old[a] != old[b] for a, b in edges)
                    cost = no*len(edges)+(1 if no else 3)*diff
                    assert direct_loss(signed, x) == cost+sum(1-old[v] for v in rim)*fields
                    words += 1
                if not no and side <= 2:
                    x = model.draw(F(1), rng, max_loss=(len(signed)-1)//16)
                    assert direct_loss(signed, x) < F(len(signed), 16)
                if no and side == 1:
                    try:
                        model.draw(F(1), rng, max_loss=(len(signed)-1)//16)
                    except ValueError:
                        pass
                    else:
                        raise AssertionError("an empty verified set returned a word")
                if not fields and side == 3:
                    fair_cost = (1 << len(model.variables))*model.partition(COLD**2)/model.partition()**2
                    assert 32767 < fair_cost < 32768
                if fields and side == 2:
                    inst = compile_neutral_sat(signed)
                    z, odds, lo, hi = neutral_planar_odds(inst)
                    expected_z = sum(count*COLD**k for k, count in expected.items())
                    assert z == expected_z
                    p = len(inst.baseline_bits)
                    assert odds == F(1, 1 << p)+(1 << p)*expected_z
                    if no:
                        assert hi < F(1, 1 << 766) < F(1, 1 << (4*p//5))
                    else:
                        assert lo > 1 << 854 > 1 << (4*p//5)
                    odds_bits.append((p, inst.rounds.width, lo.numerator.bit_length()-lo.denominator.bit_length(),
                                      hi.numerator.bit_length()-hi.denominator.bit_length()))
                count_cells += len(expected)
                rows_seen += len(signed)
                cases += 1
    return cases, rows_seen, words, count_cells, odds_bits


def rank(words):
    pivots = {}
    for word in words:
        while word:
            j = word.bit_length()-1
            if j not in pivots:
                pivots[j] = word
                break
            word ^= pivots[j]
    return len(pivots)


def mixed_square_witness(side, order):
    edges, faces, _ = grid(side)
    sides = [[tuple(sorted((v, w))) for v, w in zip(face, face[1:]+face[:1])] for face in faces]
    designated = {cycle[0] for cycle in sides}
    red = set()
    colored = 0
    for term in order:
        red.add(term)
        colored += term in designated
        if 2*colored == len(designated):
            break
    witnesses = [[] for _ in range(4)]
    for index, cycle in enumerate(sides):
        inside = [edge for edge in cycle if edge in red]
        if len(inside) in (0, 4):
            continue
        def boundary(items):
            mask = 0
            for a, b in items:
                mask ^= (1 << (a-1)) ^ (1 << (b-1))
            return mask
        vector = boundary(inside)
        assert vector and vector == boundary(set(cycle)-red)
        row, col = divmod(index, side)
        witnesses[2*(row % 2)+(col % 2)].append(vector)
    best = max(witnesses, key=len)
    assert len(best) == rank(best) and 32*len(best) >= side
    if side <= 8:
        all_terms = set(order)
        def term_mask(scope):
            return sum(1 << (v-1) for v in scope)
        width = rank(map(term_mask, red))+rank(map(term_mask, all_terms-red))-rank(map(term_mask, all_terms))
        assert width >= len(best)
    return len(best)


def width_controls(rng):
    checked = 0
    largest = []
    for side in (2, 4, 8, 16, 32, 64):
        edges, _, rim = grid(side)
        terms = [tuple(sorted(e)) for e in edges]+[(v,) for v in rim]
        values = []
        for j in range(5):
            if j == 1:
                terms.reverse()
            elif j > 1:
                rng.shuffle(terms)
            values.append(mixed_square_witness(side, terms))
            checked += 1
        if side == 64:
            largest = values
    assert 5**4*2 < 6**4
    return checked, largest


def exception_controls():
    rows = ((1, 2, 3),)
    restricted = Counter()
    for z in (0, 1):
        model = PlanarClauseLoss(rows, fixed={1: z})
        assert sum(model.histogram().values()) == 4
        restricted.update(model.histogram())
    assert restricted == {0: 7, 1: 1}
    try:
        PlanarClauseLoss(rows)
    except ValueError as e:
        assert "cubic" in str(e)
    else:
        raise AssertionError("a live cubic was accepted as a pair term")
    # A K4 pair graph is planar, and all four genuine fields adjoin its fifth vertex.
    k4_rows = []
    fresh = 5
    for a in range(1, 5):
        for b in range(a+1, 5):
            for bits in ((0, 1), (1, 0)):
                k4_rows.extend(pair_rows(a, b, bits, fresh))
                fresh += 1
        k4_rows.extend(field_rows(a, fresh, fresh+1))
        fresh += 2
    try:
        PlanarClauseLoss(k4_rows)
    except ValueError as e:
        assert "nonplanar" in str(e)
    else:
        raise AssertionError("a field anchor completing K5 was accepted")
    cert = planar_cold_certificate(k4_rows)
    assert cert.omitted_bound > 0
    free = len(cert.variables)-4
    actual = sum(COLD**direct_loss(k4_rows, dict.fromkeys(cert.variables, 0) | dict(zip(range(1, 5), z)))
                 for z in product((0, 1), repeat=4))*(1 << free)
    _, lo, hi = cert.cold_bounds()
    assert lo <= actual <= hi
    pinned_mass = sum(PlanarClauseLoss(k4_rows, fixed={1: v}).partition() for v in (0, 1))
    assert actual == pinned_mass
    for bits in product((0, 1), repeat=4):
        word = dict.fromkeys(cert.variables, 0) | dict(zip(range(1, 5), bits))
        score = cert.constant+sum(c*(-1)**(sum(word[v] for v in s) % 2) for s, c in cert.terms.items())
        assert F(2)**(-32*score)*cert.correction_probability(word)*(1 << (32*cert.omitted_bound)) == COLD**direct_loss(k4_rows, word)
    # The worst-case l1 bound on log Z can be tight to within a single bit.
    raw = field_rows(1, 2, 3)*7
    exact = PlanarClauseLoss(raw).partition()
    removed = PlanarClauseLoss(raw, omit=[(1,)])
    center, lo, hi = removed.cold_bounds()
    assert exact/center == F((1 << (64*removed.omitted_bound))+1, 1 << (32*removed.omitted_bound+1))
    assert hi/2 < exact <= hi
    rng = Random(9305)
    for _ in range(20):
        word = removed.draw_corrected(rng)
        assert set(word) == {1, 2, 3} and direct_loss(raw, word) in (0, 7)
    # Unavoidable distinct cubic terms at positive density, on the connected planar-grid core.
    extras = []
    for side in (4, 6, 8):
        core = grid_rows(side, False, True)
        number = max(max(map(abs, row)) for row in core)
        count = min((side-1)**2, len(core)//50)
        interior = [1+i*(side+1)+j for i in range(1, side) for j in range(1, side)]
        defects = [(v, number+2*j+1, number+2*j+2) for j, v in enumerate(interior[:count])]
        names, terms = characters(core+tuple(defects))
        deleted = {tuple(sorted(row[j] for j in range(3) if mask >> j & 1))
                   for row in defects for mask in range(1, 8)}
        model = PlanarClauseLoss(core+tuple(defects), names, deleted)
        assert model.omitted_bound == 7*count and 32*model.omitted_bound <= 6*(len(core)+count)
        assert sum(len(s) == 3 for s in terms) == count
        full_pair_graph = nx.Graph()
        full_pair_graph.add_edges_from((0, s[0]) if len(s) == 1 else s for s in terms if 0 < len(s) <= 2)
        assert not nx.is_planar(full_pair_graph)
        automatic = planar_cold_certificate(core+tuple(defects), names)
        assert count <= automatic.omitted_bound <= 7*count
        if side == 4:
            center, lower, upper = model.cold_bounds()
            core_z = sum(v*COLD**j for j, v in transfer(side, False, True).items())
            assert center == (4**count)*F(1, 1 << (32*count))*core_z
            assert lower <= (3+COLD)**count*core_z <= (4**count)*core_z <= upper
            assert (3+COLD)**count*core_z > (1 << (31*count))*center
        extras.append((count, automatic.omitted_bound))
    return cert.omitted_bound, removed.omitted_bound, extras


def main():
    rng = Random(431382)
    print("Literal models, words, pinned histograms, rational partitions and exact draws", literal_controls(rng), flush=True)
    print("Grid laws, native rows, gauged words, histogram entries and neutral physical envelopes", grid_controls(rng), flush=True)
    print("Balanced cuts and disjoint mixed-face ranks on 64-square sides", width_controls(rng), flush=True)
    print("Nonplanar omissions, sharp field error and growing cubic residuals", exception_controls(), flush=True)


if __name__ == '__main__':
    main()
