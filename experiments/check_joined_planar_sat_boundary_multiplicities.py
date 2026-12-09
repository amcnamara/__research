"""Compare measured interfaces, exact sector counts and native words with literal local sums."""

from fractions import Fraction
from itertools import product
from math import lcm, prod
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import forced_tail, histogram, physical_pins, ring_grid
from check_independent_field_errors_on_original_planar_sat_vertices import registered_inventory, registered_literal_replay
from check_odd_planar_reference_sectors_and_original_sat_words import make_law, old_temperature_weights
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_planar_sat_ground_counts_at_received_cuts import (
    JoinedReference, JoinedSpinLaw, NumberedJoinedSAT, PieceTree, cut_partitions, draw_index,
)
from ordinary_sat_words_near_a_maximum_planar_cut import NearCutSpinLaw, NumberedNearCutSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def joined_triangles(leaves=2):
    graph = nx.MultiGraph()
    for i in range(leaves):
        p = 3*i
        graph.add_edges_from(((p, p+1), (p, p+2), (p+1, p+2), (p+1, p+2)))
    if leaves == 2:
        graph.add_edge(0, 3)
    else:
        assert leaves == 3
        graph.add_edges_from((9, 3*i) for i in range(3))
    return graph


def joined_diamonds(count=2):
    graph = nx.MultiGraph()
    for i in range(count):
        graph.add_edges_from((4*i+u, 4*i+v) for u, v in nx.complete_graph(4).edges() if (u, v) != (0, 1))
    graph.add_edges_from((4*i+1, 4*((i+1) % count)) for i in range(count))
    return graph


def partial_field(graph, selected, *, old=0, seam=0):
    field = old
    for j, (u, v) in enumerate(graph.edges()):
        inside = int(u in selected) + int(v in selected)
        interior = 4095 if inside == 2 else seam if inside == 1 else 0
        field |= interior << (len(graph) + 12*j)
    return field | sum(1 << v for v in selected)


def independent_old_prices(law):
    # All four old endpoint cases are built by enumerating the 4096 private words.
    tables = []
    for i in range(len(law.ends)):
        field = (law.field >> (law.n + 12*i)) & 4095
        table = []
        for a, b in product((0, 1), repeat=2):
            costs = local_prices(field, a, b)
            best = min(costs)
            table.append((best, costs.count(best)))
        tables.append(table)
    result = []
    for old in range(1 << law.n):
        selected = [t[2*((old >> u) & 1) + ((old >> v) & 1)]
                    for t, (u, v) in zip(tables, law.ends, strict=True)]
        price = -old.bit_count() - 4*(old & law.field).bit_count() + sum(e for e, _ in selected)
        result.append((price, prod(c for _, c in selected)))
    return result


def explicit_sectors(tree, law):
    parts = [dict() for _ in tree.pieces]
    inside = [{v for v in p.nodes} for p in tree.pieces]
    for p, vertices, output in zip(tree.pieces, inside, parts, strict=True):
        ports = [p.nodes[v] for v in p.ports]
        for word in range(1 << len(p.nodes)):
            old = sum(((word >> j) & 1) << v for j, v in enumerate(p.nodes))
            price = -old.bit_count() - 4*(old & law.field).bit_count()
            ways = 1
            for i, (u, v) in enumerate(law.ends):
                if u in vertices and v in vertices:
                    e, g = law.local[i][2*((old >> u) & 1) + ((old >> v) & 1)]
                    price += e
                    ways *= g
            state = sum(((old >> v) & 1) << j for j, v in enumerate(ports))
            current = output.get(state)
            if current is None or price < current[0]:
                output[state] = price, ways
            elif price == current[0]:
                output[state] = price, ways + current[1]
        assert p.values == [output[i] for i in range(1 << len(ports))]
    return sum(map(len, parts))


def verify_backtrace_probabilities(tree, prices):
    by_ports = {}
    for old, (energy, count) in enumerate(prices):
        if energy == tree.floor:
            states = tuple(sum(((old >> v) & 1) << j for v, j in piece.port_index.items())
                           for piece in tree.pieces)
            by_ports[states] = by_ports.get(states, 0) + count
    checked = 0
    for states in product(*(range(len(piece.values)) for piece in tree.pieces)):
        probability = Fraction(tree.root[states[0]], tree.count)
        for parent, child in tree.children:
            weights = tree.backtrace[parent, child][states[parent]]
            probability *= Fraction(weights[states[child]], sum(weights))
        assert probability == Fraction(by_ports.get(states, 0), tree.count)
        checked += 1
    return checked


def check_all_small_cuts():
    checked = sectors = boundaries = 0
    for graph in (joined_triangles(), joined_triangles(3), joined_diamonds(), joined_diamonds(3),
                  nx.MultiGraph([(0, 1)]*3)):
        n = len(graph)
        rng = Random(4914 + n)
        for field in (0, 1, (1 << (19*n))-1,
                      partial_field(graph, set(range(min(3, n))), seam=37),
                      rng.getrandbits(19*n)):
            law = make_law(JoinedSpinLaw, graph, field, Fraction(1, 256))
            base = make_law(NearCutSpinLaw, graph, field, law.q)
            prices = independent_old_prices(law)
            floor = min(e for e, _ in prices)
            count = sum(g for e, g in prices if e == floor)
            assert (law.floor, law.g) == (base.floor, base.g) == (floor, count)
            for name, partition in cut_partitions(graph):
                tree = PieceTree(law, name, partition)
                if not tree.pieces:
                    assert n == 12 and name == "two-edge cuts"
                    continue
                tree.prepare()
                sectors += explicit_sectors(tree, law)
                boundaries += verify_backtrace_probabilities(tree, prices)
                assert (tree.floor, tree.count) == (floor, count)
                for _ in range(6):
                    old = tree.draw_old(rng)
                    assert prices[old][0] == floor
                checked += 1
            assert law.energy(law.ground_word(rng)) == floor
    print("old-word enumerations, valid trees, local sectors, exact port laws", 25, checked, sectors, boundaries, flush=True)


def first_law():
    h = joined_triangles()
    i = list(h.edges()).index((3, 5))
    return make_law(JoinedSpinLaw, h, 1 | (1 << (len(h) + 12*i + 2)), grid_weight(COLD_CELL))


def exact_thermal():
    law = first_law()
    h = joined_triangles()
    assert fill_order(nx.Graph(h))[1] == 2
    tree = PieceTree(law, "bridges", dict(cut_partitions(h))["bridges"])
    tree.prepare()
    assert [p.values for p in tree.pieces] == [[(-21, 324), (-25, 810)], [(-25, 54), (-25, 540)]]
    prices = independent_old_prices(law)
    sections = []
    for x, y in product((0, 1), repeat=2):
        data = [p for word, p in enumerate(prices) if word & 1 == x and (word >> 3) & 1 == y]
        floor = min(e for e, _ in data)
        sections.append((floor, sum(c for e, c in data if e == floor)))
    assert sections == [(-51, 104976), (-51, 524880), (-55, 131220), (-54, 3936600)]
    assert (law.floor, law.g) == (-55, 131220)
    q = law.q
    levels = histogram(law.n, law.ends, law.field)
    scaled_mass = sum(m*q**(e-law.floor) for e, m in levels.items())
    masses = old_temperature_weights(law)
    assert scaled_mass == sum(masses)
    assert law.relative_mass(Fraction(1, 10**100)) == scaled_mass
    thermal_sectors = [sum(w for word, w in enumerate(masses) if word & 1 == a and (word >> 3) & 1 == b)
                       for a, b in product((0, 1), repeat=2)]
    # A full-temperature local partition is a valid message only after multiplying
    # the true bridge table, including the private interior on that bridge.
    bond = []
    for i, _ in enumerate(law.ends):
        field = (law.field >> (law.n + 12*i)) & 4095
        bond.append([sum(q**e for e in local_prices(field, a, b))
                     for a, b in product((0, 1), repeat=2)])
    local_mass = []
    for nodes in ((0, 1, 2), (3, 4, 5)):
        out = [0, 0]
        for bits in product((0, 1), repeat=3):
            old = sum(bit << v for v, bit in zip(nodes, bits, strict=True))
            weight = q**(-old.bit_count() - 4*(old & law.field).bit_count())
            for i, (u, v) in enumerate(law.ends):
                if u in nodes and v in nodes:
                    weight *= bond[i][2*((old >> u) & 1) + ((old >> v) & 1)]
            out[bits[0]] += weight
        local_mass.append(out)
    independent_thermal = [local_mass[0][a]*local_mass[1][b] for a, b in product((0, 1), repeat=2)]
    bridge = bond[law.ends.index((0, 3))]
    assert [w*edge*q**(-law.floor) for w, edge in zip(independent_thermal, bridge, strict=True)] == thermal_sectors
    wrong_thermal = sum(abs(w/sum(independent_thermal) - v/scaled_mass)
                        for w, v in zip(independent_thermal, thermal_sectors, strict=True)) / 2
    assert wrong_thermal > Fraction(4, 5)
    independent = [0, 0, Fraction(1, 11), Fraction(10, 11)]
    tv = sum(abs(x - y / scaled_mass) for x, y in zip(independent, thermal_sectors, strict=True)) / 2
    assert tv > Fraction(4, 5)
    envelope = law.g + (1 << law.N) * q
    for e, count in levels.items():
        weight = count * q**(e-law.floor)
        accepted = Fraction(count, law.g) * law.g / envelope if e == law.floor else (
            (1 << law.N) * q / envelope * Fraction(count, 1 << law.N) * q**(e-law.floor-1)
        )
        assert accepted == weight / envelope
    tail = forced_tail(law)
    print("global sectors", sections, "levels", len(levels), "independent-minima TV", float(tv),
          "independent thermal TV", float(wrong_thermal), "global retry mean at R=1", float(envelope/scaled_mass), "accepted gap", law.energy(tail)-law.floor, flush=True)


def ring_chain(height, length):
    graph = nx.Graph()
    fields = []
    previous = None
    for i in range(length):
        piece = ring_grid(height)
        # Replace vertex 0 with an odd triangle, preserving the whole grid as a minor.
        a, b, c = sorted(piece[0])
        t = len(piece)
        piece.remove_edges_from(((0, b), (0, c)))
        piece.add_edges_from(((0, t), (t, t+1), (t+1, 0), (t, b), (t+1, c)))
        seams = []
        for j in range(int(i > 0) + int(i+1 < length)):
            u, v = 2*j+1, 2*j+2
            p = len(piece)
            piece.remove_edge(u, v)
            piece.add_edges_from(((u, p), (p, v)))
            seams.append(p)
        offset = len(graph)
        graph.add_edges_from((offset+u, offset+v) for u, v in piece.edges())
        if previous is not None:
            graph.add_edge(previous, offset+seams[0])
        previous = offset+seams[-1] if seams else None
        fields.append(offset)
    assert nx.check_planarity(graph)[0] and set(dict(graph.degree).values()) == {3}
    return graph, sum(1 << v for v in fields)


def growing():
    for h, length in ((1, 3), (2, 4), (3, 6)):
        graph, field = ring_chain(h, length)
        law = make_law(JoinedSpinLaw, graph, field, Fraction(1, 2**(40*len(graph))))
        assert length <= law.uncut and field.bit_count() == length
        assert law.price <= 7 and len(law.join.pieces) >= length
        x = law.ground_word(Random(971013))
        assert law.energy(x) == law.floor
        widths = [chart.width for p in law.join.pieces for sector in p.sections for chart in sector.charts]
        print("grid chain height, pieces, n, global b and k, local price, actual chart width", h, length,
              len(graph), law.uncut, field.bit_count(), law.price, max(widths), flush=True)


def draw_by_old_enumeration(law, rng):
    weights = old_temperature_weights(law)
    denominator = lcm(*(w.denominator for w in weights))
    old = draw_index([int(w * denominator) for w in weights], rng)
    word = old
    a, b = law.q.numerator, law.q.denominator
    for j, (u, v) in enumerate(law.ends):
        start = law.n + 12*j
        costs = local_prices((law.field >> start) & 4095, (old >> u) & 1, (old >> v) & 1)
        low, high = min(costs), max(costs)
        tickets = {e: a**(e-low) * b**(high-e) for e in set(costs)}
        word |= draw_index([tickets[e] for e in costs], rng) << start
    return word


def original_words():
    old = joined_triangles()
    rich, _ = triangle_rich_cubic(old)
    field = first_law().field
    for decorated in (False, True):
        case = independent_set_print(rich, decorated, repeats=1, seed=93243 + decorated)
        pins = physical_pins(case, case.frame(field, Random(2843)))
        receiver = NumberedJoinedSAT(case.native.printed)
        fixed = receiver.read_pins(pins)
        ref = receiver.condition(fixed)
        base = NumberedNearCutSAT(case.native.printed).condition(fixed)
        law = ref.spins
        assert (law.floor, law.g) == (base.spins.floor, base.spins.g) == (-55, 131220)
        assert law.join.name == "two-edge cuts"
        assert ref.relative_partition(Fraction(1, 100)) == base.relative_partition(Fraction(1, 100))
        costs = []
        for j, logical in enumerate((law.ground_word(Random(411)), forced_tail(law),
                                     draw_by_old_enumeration(law, Random(6271)))):
            named = ref.lift(law.parities(logical), Random(12470 + j))
            source_loss = errors_at(receiver.fibers.records, named).bit_count()
            assert source_loss == ref.loss_shift + ref.repeats * law.energy(logical)
            cost, physical = receiver.native.complete(named)
            assert case.from_physical(physical) == named and all(physical[v] == bit for v, bit in pins.items())
            assert cost == literal_loss(receiver.native.printed, physical, set(physical))
            costs.append((law.energy(logical)-law.floor, source_loss, cost))
        print("shuffled raw print", decorated, len(receiver.fibers.records), len(receiver.native.printed),
              "ground / accepted tail / fresh direct-temperature baseline", costs, flush=True)


def registered_words():
    old = joined_triangles()
    rich, _ = triangle_rich_cubic(old)
    n = len(rich)
    field = first_law().field
    blocks, factors = registered_inventory(rich)
    masks = [sum(1 << (i-1) for i in block) for block in blocks]
    rows = [(masks[u] | masks[v], t) for u, v, t, m in factors for _ in range(m)]
    fibers = BufferedSitePrograms(rows, 120*n, n)
    frame = Random(18297).getrandbits(120*n)
    for j in range(3*n):
        mask = masks[n+j]
        if (frame & mask).bit_count() % 2 != (field >> (j//3)) & 1:
            frame ^= mask & -mask
    ref = JoinedReference(fibers, frame, grid_weight(COLD_CELL))
    law = ref.spins
    assert law.floor == -55 and law.g == 131220 and law.join.name == "two-edge cuts"
    named_ground = ref.draw(Random(722510))
    positive = forced_tail(law)
    named_tail = ref.lift(law.parities(positive), Random(722511))
    for label, named in (("fresh", named_ground), ("accepted-tail", named_tail)):
        assert (named & fibers.pinned) == (frame & fibers.pinned)
        logical = sum(((named & mask).bit_count() % 2) << i for i, mask in enumerate(masks[:n]))
        print("registered joined", label, "old bits", logical & ((1 << len(old))-1), flush=True)
        registered_literal_replay(rich, field, logical, original_vertices=len(old), named_exterior=named)


def opposed_piece_gauges():
    graph, low = ring_chain(2, 4)
    blocks = dict(cut_partitions(graph))["bridges"]
    high = set().union(*blocks[1::2])
    field = partial_field(graph, high, seam=3999) ^ low
    law = make_law(JoinedSpinLaw, graph, field, Fraction(1, 2**(40*len(graph))))
    assert law.price <= 7 and 0 < sum(p.flipped for p in law.join.pieces) < len(law.join.pieces)
    assert min(field.bit_count(), law.N-field.bit_count()) > law.N // 3
    assert 3*law.deficit+1 > graph.number_of_edges()
    base = make_law(NearCutSpinLaw, graph, field, law.q)
    assert base.groups == ((),) and (base.floor, base.g) == (law.floor, law.g)
    assert law.energy(law.ground_word(Random(65703))) == law.floor
    print("opposed local gauges size, errors under best global sign, local price, actual flipped pieces",
          law.N, min(field.bit_count(), law.N-field.bit_count()), law.price,
          sum(p.flipped for p in law.join.pieces), "old budget and one actual width", 3*base.deficit+1, base.best[0].width, flush=True)


def overlap_retries():
    model, _ = ring_chain(3, 2)
    block = dict(cut_partitions(model))["bridges"][0]
    leaf = model.subgraph(block).copy()
    port, = (v for v, d in leaf.degree() if d == 2)
    leaves = 4
    graph = nx.Graph()
    graph.add_edge(0, 1)
    field = 0
    for i in range(leaves):
        offset = len(graph)
        graph.add_edges_from((offset+u, offset+v) for u, v in leaf.edges())
        graph.add_edge(i // 2, offset+port)
        field |= (1 << offset) | (1 << (offset+port))
    law = make_law(JoinedSpinLaw, graph, field, Fraction(1, 64))
    tree = PieceTree(law, "bridges", dict(cut_partitions(graph))["bridges"])
    tree.prepare()
    leaves_seen = 0
    for p in tree.pieces:
        if len(p.nodes) > 1:
            leaves_seen += 1
            assert [e for e, _ in p.values] == [-648, -653]
            assert p.sections[1].envelope == 3 * p.values[1][1]
    assert leaves_seen == leaves and tree.floor == law.floor and tree.count == law.g
    x = tree.draw_old(Random(52379))
    assert all((x >> (2+i*len(leaf)+port)) & 1 for i in range(leaves))
    print("overlapping-chart leaves, old sites, independent whole-tree retry mean", leaves_seen,
          len(graph), 3**leaves_seen, flush=True)


def growing_numbered_files():
    graph, field = ring_chain(1, 2)
    rich, _ = triangle_rich_cubic(graph)
    for decorated in (False, True):
        case = independent_set_print(rich, decorated, repeats=1, seed=18947 + decorated)
        pins = physical_pins(case, case.frame(field, Random(2531)))
        supplied = case.native.printed
        del case
        receiver = NumberedJoinedSAT(supplied)
        ref = receiver.condition(receiver.read_pins(pins))
        law = ref.spins
        assert len(law.join.pieces) >= 2
        logical = forced_tail(law)
        named = ref.lift(law.parities(logical), Random(38237))
        cost, word = receiver.native.complete(named)
        assert all(word[v] == bit for v, bit in pins.items())
        assert literal_loss(supplied, word, set(word)) == cost
        print("growing chain raw return", len(graph), decorated, len(receiver.fibers.records), len(supplied),
              "actual gap and cost", law.energy(logical)-law.floor, cost, flush=True)
        del word, receiver, ref, law, supplied


if __name__ == "__main__":
    check_all_small_cuts()
    exact_thermal()
    growing()
    opposed_piece_gauges()
    overlap_retries()
    original_words()
    registered_words()
    growing_numbered_files()
