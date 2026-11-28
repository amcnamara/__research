"""Check joint planar messages, uncut state sweeps and overlapping-loop costs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_counted_boundaries_on_a_private_clause_cycle import forbidden
from check_finite_windows_for_cold_clauses import chain_fixture, triangle_fixture
from check_planar_cold_clause_partition import pair_rows
from counted_boundaries_on_a_private_clause_cycle import BITS, CountedClauseCycle, CyclePacket, matrix_power
from finite_windows_for_cold_clauses import COLD, cut_helper_factor, native_tables, split_cycle, window_mass
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from noncommuting_signed_boundary_counts import typed_cycle
from planar_face_spin_weights import binary_log_floor


def triangle_laps(count, kind, *, grouped=False, local_groups=False):
    marks = [(a, b) for j in range(count) for a, b in
             ((2*j+1, 2*j+2), (2*j+2, 2*j+3), (2*j+3, 2*j+1))]
    corners = ((1, 0),) if kind == "ordered" else ((1, 0), (0, 1))
    core = tuple(row for i, (a, b) in enumerate(marks) for corner in corners
                 for row in pair_rows(a, b, corner, 2*count+2+i))
    order = []
    for group in (range(2) if grouped else (None,)):
        triangles = [j for j in range(count) if group is None or j % 2 == group]
        if local_groups:
            if grouped or count % 44:
                raise ValueError("the shared geometry control groups complete batches of 44")
            triangles = [j for start in range(0, count, 44) for parity in BITS
                         for j in range(start+parity, start+44, 2)]
        for role in range(3):
            third = (2 % len(triangles)) if role == 2 else 0
            order.extend(3*j+role for j in triangles[third:]+triangles[:third])
    if kind == "ordered":
        types = [(j//3 % 2, 1-j//3 % 2) for j in range(len(marks))]
        return typed_cycle(core, marks, types, order)
    packets = []
    fresh = 5*count+2
    for j, i in enumerate(order):
        left, right, z = fresh+j, fresh+(j+1) % len(order), fresh+len(order)+j
        rows = [row for corner in ((0, 0), (1, 1)) for row in pair_rows(*marks[i], corner, left)] * 16
        packets.append(CyclePacket(marks[i], left, right, (z,), tuple([*rows, (left, right, z)])))
    return CountedClauseCycle(core, packets)


def dense_block():
    edges = ((1, 2), (2, 3), (3, 1), (2, 4), (4, 3), (4, 5))
    rows = tuple(row for j, (a, b) in enumerate(edges) for corner in ((1, 0), (0, 1))
                 for row in pair_rows(a, b, corner, 6+j))
    return typed_cycle(rows, edges, [(j % 2, 1-j % 2) for j in range(6)], (0, 5, 2, 1, 3, 4))


def visible_sum(law, pins, stride=None):
    """Independently enumerate the original core spins and use each printed ordered conditional."""
    live = sorted(set(law.core.variables).difference(law.core.free))
    tables = native_tables(law)
    if stride is None:
        cuts, windows = (), [tuple(range(len(tables)))]
    else:
        cuts, windows, _ = split_cycle(law, stride)
    total = F(0)
    for bits in product(BITS, repeat=len(live)):
        word = dict.fromkeys(law.core.free, 0) | {0: 0} | dict(zip(live, bits))
        if any(word[a] ^ word[b] != v for (a, b), v in pins.items()):
            continue
        diffs = [word[p.packet.edge[0]] ^ word[p.packet.edge[1]] for p in law.transfers]
        total += COLD ** direct_loss(law.core_rows, word) * prod(
            window_mass(tables, sites, [diffs[i] for i in sites], not cuts) for sites in windows)
    return total * (1 << len(law.core.free)) * cut_helper_factor(law, cuts)


def forest(network, rng):
    edges = list(network.ends)
    rng.shuffle(edges)
    sets = nx.utils.UnionFind(network.nodes)
    result = []
    for i in edges:
        a, b = network.ends[i]
        if sets[a] != sets[b]:
            sets.union(a, b)
            result.append(i)
    return result


def small_checks(rng):
    checked = draws = 0
    for law in (chain_fixture(5), triangle_fixture(16), triangle_laps(2, "ordered"), dense_block()):
        model = BlockWindowLaw(law)
        edges = tuple(model.edge_block)
        for count in range(4):
            pins = {e: rng.randrange(2) for e in rng.sample(edges, min(count, len(edges)))}
            direct = visible_sum(law, pins)
            reversed_order = model.block_order()[::-1]
            assert model.full_mass(pins=pins) == model.full_mass(reversed_order, pins) == direct
            if direct:
                sample = model.draw(reversed_order, rng, pins=pins)
                assert set(sample) == set(law.core.variables) | {v for f in law.transfers
                                                                 for v in (f.packet.left, *f.packet.helpers)}
                assert all(sample[a] ^ sample[b] == v for (a, b), v in pins.items())
                draws += 1
            for stride in (1, 2, 3, 4, 22):
                cut = visible_sum(law, pins, stride)
                net = model.window_network(stride)
                expected = (COLD ** net.deleted * cut, cut)
                assert model.cut_interval(stride, reversed_order, pins) == expected
                for absorb in BITS:
                    network = model.window_network(stride, absorb=bool(absorb))
                    assert network.interval(pins=pins) == network.interval(forest(network, rng), pins) == expected
                    checked += 2
    law = triangle_fixture(16)
    cost = Counter(direct_loss(law.clauses, dict(enumerate(bits, 1))) for bits in product(BITS, repeat=12))
    assert min(cost) == 18
    assert BlockWindowLaw(law).full_mass() == sum(n*COLD**d for d, n in cost.items())
    return checked, draws, sum(cost.values())


def linked_theta_windows(modules):
    # Two windows per module share three genuinely correlated triangle blocks.
    # A fourth triangle links consecutive modules by a two-incidence path.
    size = 44*modules
    slots = {}
    for j in range(modules):
        for k in range(3):
            slots[44*j+k+1] = (("theta", j, k), 0)
            slots[44*j+22+k+1] = (("theta", j, k), 1)
        if j+1 < modules:
            slots[44*j+22+4] = (("join", j), 0)
            slots[44*(j+1)+4] = (("join", j), 1)
    for i in range(size):
        slots.setdefault(i, (("bridge", i), 0))
    current = 1
    blocks = {}
    for key, _ in slots.values():
        if key in blocks:
            continue
        if key[0] == "bridge":
            blocks[key] = ((current, current+1),)
            current += 1
        else:
            blocks[key] = ((current, current+1), (current+1, current+2), (current+2, current))
            current += 2
    core = []
    fresh = current+1
    for edges in blocks.values():
        for a, b in edges:
            core.extend(row for corner in ((0, 1), (1, 0)) for row in pair_rows(a, b, corner, fresh))
            fresh += 1
    packets = []
    for i in range(size):
        key, j = slots[i]
        edge = blocks[key][j]
        left, right, z = fresh+i, fresh+(i+1) % size, fresh+size+i
        rows = []
        if i % 22:
            for h, desired in ((left, i % 2), (right, 1-i % 2)):
                rows.extend(forbidden((*edge, h), (x, y, 1-desired)) for x, y in product(BITS, repeat=2)
                            for _ in range(1+(x ^ y)))
        packets.append(CyclePacket(edge, left, right, (z,), tuple([*rows, (left, right, z)])))
    return CountedClauseCycle(tuple(core), packets)


def growing_loops():
    results = []
    for modules in (1, 2, 4):
        law = linked_theta_windows(modules)
        model = BlockWindowLaw(law)
        network = model.window_network()
        tree, at, _ = network.routes()
        rank = len(network.ends) - tree.number_of_edges()
        assert rank == 2*modules and max(map(len, at.values())) == 2
        lo, hi = network.interval()
        assert network.deleted == 2*modules and (lo, hi) == model.cut_interval()
        z = model.full_mass()
        assert lo <= z <= hi and z >= 1 and 128*network.deleted <= 6*len(law.clauses)
        results.append((modules, len(law.clauses), rank, model.state_boundary()[1]))
    return results


def scalar_triangle_controls():
    results = []
    t = COLD
    h = (1+t, 2, 2, 2)
    for n in (22, 44):
        law = triangle_laps(n, "scalar")
        model = BlockWindowLaw(law)
        net = model.window_network()
        tree, _, _ = net.routes()
        rank = len(net.ends)-tree.number_of_edges()
        assert nx.is_connected(tree) and rank == 38*(n//22)+1
        hp = matrix_power(h, 3*n)
        z = (1 << (3*n+1)) * (t**48 + 3*t**18)**n * (hp[0]+hp[3])
        assert z == model.full_mass()
        collapsed = model.window_network(absorb=True)
        interval = collapsed.interval()
        assert not collapsed.ends and interval == model.cut_interval()
        _, windows, d = split_cycle(law)
        core = (1 << (3*n+1)) * (1+3*t*t)**n
        p = 2*t*t/(1+3*t*t)
        p11 = t*t/(1+3*t*t)
        mean = t**16*(1-p)+p
        joint = (1-2*p+p11)*t**32 + 2*(p-p11)*t**16 + p11
        ratio = joint/mean**2
        assert ratio > 1
        triple = (t**48+3*t**18)/(1+3*t*t)
        third = triple * mean**3 / joint**3
        assert F(1, 1 << 4604) < third < F(1, 1 << 4603)
        separate = core * (1 << len(windows)) * prod(
            sum(matrix_power(h, len(w))) * mean ** len(w) for w in windows)
        corrected = separate / (1 << (128*d))
        assert corrected/z > 1 << (6*len(law.clauses))
        pairs = separate * ratio ** (61*(n//22))
        assert pairs * third ** (20*(n//22)) == interval[1]
        results.append((n, rank, d, binary_log_floor(corrected/z),
                        binary_log_floor(pairs/z)-128*d, 6*len(law.clauses)))
    return results


def signed_lap_controls():
    results = []
    for n in (22, 44):
        for grouped in BITS:
            law = triangle_laps(n, "ordered", grouped=bool(grouped))
            model = BlockWindowLaw(law)
            assert law.trace_witness is not None and len(law.clauses) == 45*n
            z = model.full_mass()
            lo, hi = model.cut_interval()
            d = model.window_network().deleted
            center = hi / (1 << (128*d))
            assert lo <= z <= hi and 128*d <= 6*len(law.clauses)
            assert (z >= 1 and center**2 > F(1, 1 << (13*45*n))) if not grouped else (
                z <= F(1, 1 << (13*45*n)) and center**2 < F(1, 1 << (13*45*n)))
            results.append((n, grouped, model.state_boundary()[1], binary_log_floor(z), binary_log_floor(center)))
    return results


def shared_geometry_controls():
    result = []
    for n in (44, 88):
        labels = []
        for grouped in BITS:
            law = triangle_laps(n, "ordered", local_groups=bool(grouped))
            model = BlockWindowLaw(law)
            net = model.window_network()
            tree, _, _ = net.routes()
            rank = len(net.ends)-tree.number_of_edges()
            assert nx.is_connected(tree) and rank == 38*(n//22)+1 and model.state_boundary()[1] == 9
            labels.append({f.packet.edge: f.matrices for f in law.transfers})
            # All three edges incident to a triangle have the printed type of its first vertex.
            types = [((min(f.packet.edge)-1)//2) % 2 for f in law.transfers]
            conflicts = sum(a == b for a, b in zip(types, types[1:]+types[:1]))
            assert conflicts == (3*n-6*(n//44) if grouped else 0)
            assert not grouped or 16*conflicts >= len(law.clauses)
            z = model.full_mass()
            if grouped:
                assert z <= F(1, 1 << (13*45*n))
            else:
                assert z >= 1
            result.append((n, grouped, rank, conflicts, binary_log_floor(z)))
        assert labels[0] == labels[1]
    return result


if __name__ == "__main__":
    rng = Random(723159)
    print("Joint pinned comparisons, full sampled words and literal triangle assignments", small_checks(rng), flush=True)
    print("Linked modules, original clauses, feedback rank and state sweep width", growing_loops(), flush=True)
    print("Triangle count, connected feedback rank, deletion cost, product and pair overestimate bits, budget",
          scalar_triangle_controls(), flush=True)
    print("Triangles, grouped order, state width, exact log floor and centered cut log floor",
          signed_lap_controls(), flush=True)
    print("Same named signed types, connected feedback rank, exact minimum and cold log floor",
          shared_geometry_controls(), flush=True)
