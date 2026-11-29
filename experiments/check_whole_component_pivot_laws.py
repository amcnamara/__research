"""Test whole-factor marginals, signed forest witnesses, ordinary covers, and exact loss on lifts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from a_satisfiable_charge_on_a_whole_component_cover import attach_charged_cycles, conjugate_cayley_graph
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import literal_score, pad, transformed
from spreading_whole_compact_components import WholeComponentCover, certified_layers
from whole_component_pivot_laws import (
    forest_word, joint_odd_law, model_from_rows, native_forest_word, overlap_law, pair_conflicts, phase,
)


def cycle_clique(girth, charge, half):
    """One exterior cycle per clique vertex, with each edge pivot shared by its two endpoints."""
    vertices = range(girth+1)
    pivots = {edge: i+1 for i, edge in enumerate(combinations(vertices, 2))}
    fresh = len(pivots)+1
    rows = []
    for u in vertices:
        sites = range(fresh, fresh+girth)
        fresh += girth
        for j, v in enumerate(w for w in vertices if w != u):
            p = pivots[tuple(sorted((u, v)))]
            # With odd-length cycles their number is even; even length gives phase zero.
            if charge and u == j == 0:
                p = -p
            rows.append((p, sites[j], sites[(j+1) % girth]))
    return model_from_rows(pad(rows, tuple(pivots.values()), fresh, half), half)


def triangle_and_path():
    rows = [(1, 4, 5), (2, 5, 6), (3, 6, 4), (1, 7, 8), (2, 8, 9), (3, 9, 10)]
    return model_from_rows(pad(rows, (1, 2, 3), 11))


def words_of(model, c):
    words = []
    for values in product((0, 1), repeat=len(model.sites[c])):
        word = dict(zip(model.sites[c], values, strict=True))
        for p, a, b in model.by_component[c]:
            word[abs(p)] = word[abs(a)] ^ word[abs(b)] ^ phase((p, a, b))
        assert all(any(word[abs(v)] == (v > 0) for v in row) for row in model.by_component[c])
        words.append(word)
    return words


def exact_join(model, comps):
    result = [dict()]
    for c in comps:
        words = words_of(model, c)
        result = [left | right for left in result for right in words
                  if all(left[k] == right[k] for k in left.keys() & right.keys())]
    return result


def marginal(words, names):
    counts = Counter(tuple(word[v] for v in names) for word in words)
    return {k: Fraction(n, len(words)) for k, n in counts.items()}


def laws_and_words():
    model = triangle_and_path()
    conflict, = pair_conflicts(model)
    c, d, shared = conflict
    images = [overlap_law(model.by_component[q], shared) for q in (c, d)]
    assert sorted(len(basis) for _, _, basis in images) == [2, 3]
    word, deficient = joint_odd_law(model)
    assert word and set(deficient.values()) == {1}
    for q, (names, origin, generators) in zip((c, d), images):
        exact = marginal(words_of(model, q), names)
        span = {origin}
        for g in generators:
            span |= {x ^ g for x in span}
        expected = {tuple((x >> i) & 1 for i in range(len(names))): Fraction(1, len(span)) for x in span}
        assert exact == expected
    records = []
    for g, half in ((3, 15), (4, 2), (7, 2)):
        for charge in (False, True):
            model = cycle_clique(g, charge, half)
            assert not pair_conflicts(model)
            if g <= 4:
                globally, deficient = joint_odd_law(model)
                assert (globally is None) == charge
                if globally:
                    assert not deficient
            word, loss, price = forest_word(model)
            assert price == 1 and loss <= price and 32*loss < 3*len(model.rows)
            active = [c for c, sites in model.sites.items() if len(sites) == g]
            assert len(active) == g+1
            if g == 3:
                joins = {comp: exact_join(model, comp) for size in range(4) for comp in combinations(active, size)}
                for comps, full in joins.items():
                    assert full
                    sampled, deficient = joint_odd_law(model, comps, Random(53))
                    assert not deficient and sampled in full
                    for smaller in combinations(comps, max(0, len(comps)-1)):
                        prior = joins[smaller]
                        names = sorted(prior[0])
                        assert marginal(full, names) == marginal(prior, names)
                largest = exact_join(model, active)
                assert (not largest) == charge
            records.append((g, half, charge, len(model.rows), price, loss))
    return tuple(len(r[-1]) for r in images), records


def repaired_cover(rng):
    model = triangle_and_path()
    base = Counter(tuple(row) for row in model.rows)
    results = []
    for randomize in (False, True):
        cover = WholeComponentCover(model, 12, rng if randomize else None)
        before = len(list(cover.squares()))
        exterior = {(v, i): rng.randrange(2) for vs in model.sites.values() for v in vs for i in range(12)}
        before_loss = cover.optimized_loss(exterior)
        changes = cover.remove_squares()
        parts = nx.number_connected_components(cover.graph)
        merges = cover.connect()
        assert not list(cover.squares()) and nx.is_connected(cover.graph)
        assert before >= changes and merges == parts-1
        assert abs(cover.optimized_loss(exterior)-before_loss) <= 2*(changes+merges)
        rows = cover.print_rows()
        def project(v):
            x = (abs(v)-1)//cover.layers+1
            return x if v > 0 else -x
        assert Counter(tuple(map(project, row)) for row in rows) == Counter({k: 12*v for k, v in base.items()})
        lifted = model_from_rows(rows)
        assert nx.is_connected(lifted.interaction) and not pair_conflicts(lifted)
        assert Counter(len(s) for s in lifted.sites.values()) == Counter({
            k: 12*v for k, v in Counter(len(s) for s in model.sites.values()).items()})
        results.append((before, changes, merges, len(rows)))
    cyclic = cycle_clique(3, False, 2)
    disconnected = WholeComponentCover(cyclic, 5)
    assert not list(disconnected.squares()) and nx.number_connected_components(disconnected.graph) == 5
    assert disconnected.connect() == 4 and nx.is_connected(disconnected.graph)
    assert not list(disconnected.squares()) and not pair_conflicts(model_from_rows(disconnected.print_rows(), 2))
    results.append((0, 0, 4, len(disconnected.print_rows())))
    return results


def native_passage(rng):
    model = cycle_clique(3, True, 15)
    checks = []
    for decorated in (False, True):
        physical = [row for block in print_native(model.rows, decorated)[2] for row in block]
        shuffled, _ = transformed(physical, rng)
        word, failures, price = native_forest_word(shuffled)
        assert literal_score(shuffled, word) == failures <= price and 32*failures < 3*len(model.rows)
        checks.append((len(physical), len(word), failures, price))
    return checks


def full_star_expectation():
    """Compare independent slot choices to choices of complete exterior words on a 15+15 instance."""
    rng = Random(4931)
    model = cycle_clique(3, True, 15)
    base = WholeComponentCover(model, 1)
    active = [c for c, sites in model.sites.items() if len(sites) == 3]
    bits = {}
    for c, sites in model.sites.items():
        for v in sites:
            first = rng.randrange(2)
            bits[v] = (first, 1-first if c in active else first)
    base_costs = []
    for choices in product(range(2), repeat=len(active)):
        selected = dict(zip(active, choices, strict=True))
        word = {(v, 0): bits[v][selected.get(c, 0)] for c, sites in model.sites.items() for v in sites}
        base_costs.append(base.optimized_loss(word))
    expected = Fraction()
    for p in model.pivots:
        sides = [[1], [1]]
        for old, _, (z, a, b) in base.slots:
            if old != p:
                continue
            hits = sum(bits[abs(a)][j] != (a > 0) and bits[abs(b)][j] != (b > 0) for j in range(2))
            side = sides[z > 0]
            sides[z > 0] = [missing*(2-hits)+previous*hits for missing, previous in
                            zip(side+[0], [0]+side, strict=True)]
        positive, negative = sides
        assert len(positive) == len(negative) == 16
        expected += Fraction(sum(min(a, b)*u*v for a, u in enumerate(positive)
                                 for b, v in enumerate(negative)), 2**30)
    assert expected == Fraction(sum(base_costs), len(base_costs)) and len(set(base_costs)) > 1
    return len(model.rows), (min(base_costs), max(base_costs)), 2*expected


def planted_charge():
    rng = Random(12101)
    base = cycle_clique(3, False, 15)
    old = {abs(v) for row in base.rows for v in row}
    passed, deficient = joint_odd_law(base)
    assert passed and not deficient
    record = []
    for degree in (3, 4, 6):
        graph = nx.complete_graph(4) if degree == 3 else conjugate_cayley_graph(degree)
        girth = nx.girth(graph)
        assert girth >= degree and nx.is_connected(graph)
        half = 15 if degree < 6 else 2
        source = base if half == 15 else cycle_clique(3, False, half)
        names = old if half == 15 else {abs(v) for row in source.rows for v in row}
        rows, core = attach_charged_cycles(source.rows, graph, half)
        multiplicities = Counter(abs(v) for row in core for v in row)
        assert set(multiplicities.values()) == {2} and sum(map(phase, core)) % 2 == 1
        model = model_from_rows(rows, half)
        assert nx.is_connected(model.interaction)
        assert not next(WholeComponentCover(model, 1).squares(), None)
        for _ in range(3):
            raw = {v: rng.randrange(2) for v in names}
            extended = {abs(v): raw.get(abs(v), 1) for row in rows for v in row}
            assert literal_score(source.rows, raw) == literal_score(rows, extended)
        if degree == 3:
            assert joint_odd_law(model) == (None, None)
            assert literal_score(rows, {abs(v): passed.get(abs(v), 1) for row in rows for v in row}) == 0
        record.append((degree, len(graph), girth, len(rows), len(core)))
    return record


def complete_corner_model():
    """All corner patterns at four distinct components give an exactly priced balanced 2+2 toy."""
    corners = tuple(product(range(4), repeat=4))
    rows = []
    for i, chosen in enumerate(corners, 1):
        for j, pattern in enumerate(chosen):
            a, b = len(corners)+1+2*j, len(corners)+2+2*j
            rows.append((i if j < 2 else -i, -a if pattern & 1 else a, -b if pattern & 2 else b))
    return model_from_rows(rows, 2)


def exact_two_layer_optimum(cover):
    """Count all 65,536 exterior words simultaneously, with one bit for each assignment."""
    assert cover.layers == 2
    names = sorted((v, i) for vs in cover.model.sites.values() for v in vs for i in range(2))
    width = 1 << len(names)
    universe = (1 << width)-1
    columns = {}
    for j, v in enumerate(names):
        run = 1 << j
        columns[v] = (((1 << run)-1) << run) * (universe//((1 << (2*run))-1))
    stars = {}
    for p, c, (first, a, b) in cover.slots:
        for i, copy in enumerate(cover.perms[p, c]):
            ma, mb = columns[abs(a), copy], columns[abs(b), copy]
            event = (universe ^ ma if a > 0 else ma) & (universe ^ mb if b > 0 else mb)
            sides = stars.setdefault((p, i), ([], []))
            sides[int(first > 0)].append(event)
    planes = []
    for (a, b), (c, d) in stars.values():
        for hit in (((a | b) & (c | d)), (a & b & c & d)):
            j = 0
            while hit:
                if j == len(planes):
                    planes.append(hit)
                    break
                hit, planes[j] = hit & planes[j], hit ^ planes[j]
                j += 1
    keep, optimum = universe, 0
    for j in reversed(range(len(planes))):
        zeros = keep & ~planes[j]
        if zeros:
            keep = zeros
        else:
            optimum |= 1 << j
    first = (keep & -keep).bit_length()-1
    word = {v: (first >> j) & 1 for j, v in enumerate(names)}
    assert cover.optimized_loss(word) == optimum
    return optimum


def gap_charge(rng):
    model = complete_corner_model()
    identity = WholeComponentCover(model, 2)
    base = WholeComponentCover(model, 1)
    components = sorted(model.sites)
    ext = {(v, j): rng.randrange(2) for c in components for v in model.sites[c] for j in range(2)}
    base_costs = []
    for pattern in product(range(2), repeat=4):
        bits = {(v, 0): ext[v, j] for c, j in zip(components, pattern) for v in model.sites[c]}
        base_costs.append(base.optimized_loss(bits))
    assert set(base_costs) == {50}
    expectation = 0
    shift = list(product(range(2), repeat=4))
    for p in model.pivots:
        slots = [(c, row) for old, c, row in identity.slots if old == p]
        for j in range(2):
            for profile in shift:
                signs = Counter()
                for (c, (z, a, b)), flip in zip(slots, profile, strict=True):
                    if ext[abs(a), j ^ flip] != (a > 0) and ext[abs(b), j ^ flip] != (b > 0):
                        signs[z > 0] += 1
                expectation += min(signs[True], signs[False])
    assert Fraction(expectation, len(shift)) == 2*Fraction(sum(base_costs), len(base_costs))
    costs = [exact_two_layer_optimum(identity)]
    for _ in range(3):
        cover = WholeComponentCover(model, 2, rng)
        costs.append(exact_two_layer_optimum(cover))
        before = cover.optimized_loss(ext)
        p, c, _ = rng.choice(cover.slots)
        cover._swap(p, c, 0, 1)
        assert abs(before-cover.optimized_loss(ext)) <= 2
    assert costs[0] == 100 and min(costs) < 100
    assert certified_layers(1024, 256, Fraction(1, 32)) > 16*256**4
    return len(model.rows), 50, expectation//len(shift), costs


if __name__ == "__main__":
    rng = Random(312936)
    print("Complete shared laws, cyclic gluing, forest price and verified losses", laws_and_words(), flush=True)
    print("Four-cycles, repairing switches, connecting switches and printed clauses", repaired_cover(rng), flush=True)
    print("2+2 cost, exact fixed-word expectation and exhaustive two-layer minima", gap_charge(rng), flush=True)
    print("Full 15+15 base range and expected two-layer cost", full_star_expectation(), flush=True)
    print("Both renamed microscopic prints, actual verifier and forest price", native_passage(rng), flush=True)
    print("Charged blocks: degree, core vertices and girth, all ordinary rows, XOR rows", planted_charge(), flush=True)
