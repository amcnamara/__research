"""Compare literal refinements, both full fixtures, and the two-sheet reference layout."""

from collections import Counter
from fractions import Fraction
from itertools import chain
from math import isqrt
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from boolean_gates_in_four_lift_matchings import EVEN
from check_random_row_on_the_robust_parity_reprint import old_formula, old_loss
from check_sat_loss_at_five_row_junctions import print_native
from ordinary_clause_covers_at_five_row_junctions import ordinary_cover
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, clause_gate_blocks
from sampler_local_views import mgg_edges
from signed_pair_summaries_on_affine_sat import clauses_for
from stable_signed_colors_on_robust_reprints import (
    NativePacket, ParitySkeleton, batched_cover, native_rounds, reference_batches,
    reference_translate, signature, translated_links, passive_paths, three_round_partition,
)


def literal_rounds(inputs):
    """Synchronous refinement on every actual literal, complement partner and clause."""
    adjacency, roles, ends = [], [], [0]
    for clauses in inputs:
        names = sorted({abs(x) for c in clauses for x in c})
        start = len(roles)
        index = {v: start+2*j for j, v in enumerate(names)}
        for v in names:
            adjacency.extend(([index[v]+1], [index[v]]))
            roles.extend((0, 0))
        for c in clauses:
            j = len(roles)
            neighbors = [index[abs(x)]+(x < 0) for x in c]
            adjacency.append(neighbors)
            roles.append(1)
            for i in neighbors:
                adjacency[i].append(j)
        ends.append(len(roles))
    old = roles
    previous = len(set(old))
    history = []
    while True:
        keys = [signature(color, Counter(old[i] for i in adj)) for color, adj in zip(old, adjacency)]
        labels = {key: j for j, key in enumerate(sorted(set(keys)))}
        old = [labels[key] for key in keys]
        history.append([Counter(old[a:b]) for a, b in zip(ends, ends[1:])])
        if len(labels) == previous:
            return history
        previous = len(labels)


def scramble(rows, seed):
    rng = Random(seed)
    names = sorted({abs(x) for c in rows for x in c})
    renamed = names.copy()
    rng.shuffle(renamed)
    mapping = {v: w*rng.choice((-1, 1)) for v, w in zip(names, renamed)}
    output = []
    for c in rows:
        literals = [mapping[abs(x)]*(1 if x > 0 else -1) for x in c]
        rng.shuffle(literals)
        output.append(literals)
    rng.shuffle(output)
    return output


def cell_multiplicities(histograms):
    a, b = histograms
    return Counter((a[i], b[i]) for i in (a.keys() | b.keys()))


def fast_stable(executable, skeletons, decorated):
    packet = NativePacket(decorated)
    data = [str(len(packet.initial))]
    for role, neighbors in zip(packet.initial, packet.neighbors):
        data.append(' '.join(map(str, (role, len(neighbors), *neighbors))))
    for s in skeletons:
        assert set(s.populations) == set(s.counts) == {1}
        data.append(f'{len(s.populations)} {len(s.groups)}')
        data.extend(' '.join(map(str, group)) for group in s.groups)
    result = run([executable], input='\n'.join(data), text=True, capture_output=True, check=True)
    return {(a, b): count for a, b, count in
            (map(int, line.split()) for line in result.stdout.splitlines())}


def expanded(skeleton, charges, decorated):
    ordinary = []
    for fibers, rhs in zip(skeleton.groups, charges):
        for i, address in enumerate(EVEN):
            sites = tuple(1+2*v+((address >> p) & 1) for p, v in enumerate(fibers))
            ordinary.extend(clauses_for((sites,), (rhs >> i) & 1))
    return list(chain.from_iterable(print_native(ordinary, decorated)[2]))


def literal_controls(executable):
    single = ParitySkeleton(3, [(0, 1, 2)])
    twin = ParitySkeleton(5, [(0, 1, 2), (0, 3, 4)])
    chain3 = ParitySkeleton(5, [(0, 1, 2), (0, 3, 4), (1, 2, 4)])
    repeats = ParitySkeleton(5, [(0, 1, 2), (0, 3, 4), (0, 1, 2)])
    words = rounds = 0
    for d in (False, True):
        for graph_pair, charges in [
                *(([single, single], [[i], [15-i]]) for i in range(8)),
                ([twin, twin], [[0, 15], [5, 9]]),
                ([chain3, repeats], [[1, 12, 13], [10, 5, 2]])]:
            actual = [scramble(expanded(s, c, d), seed=301+sum(c))
                      for s, c in zip(graph_pair, charges)]
            direct = literal_rounds(actual)
            compressed = native_rounds(graph_pair, d)
            assert direct == compressed
            assert fast_stable(executable, graph_pair, d) == cell_multiplicities(direct[-1])
            words += sum(len(rows) for rows in actual)
            rounds += len(direct)
    return words, rounds


def fixtures(executable):
    old = [old_formula(v) for v in (True, False)]
    assert [min(old_loss(c, x) for x in range(16)) for c in old] == [0, 2]
    before = literal_rounds([scramble(c, 110+i) for i, c in enumerate(old)])[-1]
    assert before[0] == before[1] and len(before[0]) == 3
    sk = [ParitySkeleton.from_lift(RobustMatchingLift(c, 13)) for c in old]
    coarse = [three_round_partition(*passive_paths(c)) for c in old]
    assert all(len(s.populations) == 18874 and len(s.groups) == 67160 for s in sk)
    for d, probe, expected, class_counts in [
            (False, 29, (26624, 26720), (12, 30, 75)),
            (True, 34, (1745856, 1745920), (13, 40, 97))]:
        history = native_rounds(sk, d, stop_at_split=True)
        assert history == native_rounds(coarse, d, limit=3)
        assert [len(h[0].keys() | h[1].keys()) for h in history] == list(class_counts)
        assert len(history) == 3 and all(a == b for a, b in history[:-1])
        assert tuple(h[probe] for h in history[-1]) == expected
        stable = fast_stable(executable, sk, d)
        spectrum = {2: 1, 4: 18874, 16: 1007400, 32: 1074560 if d else 671600, 64: 67160}
        assert stable == {key: v for k, v in spectrum.items() for key in [(0, k), (k, 0)]}
        print("Default fixture, decorated, third-round counts, stable population spectrum",
              d, expected, spectrum, flush=True)


def gate_layout(clauses, tags, side):
    """Get actual printed gate, hub-index and passive-port attachments with sheet names removed."""
    last_old = max(abs(v) for c in clauses for v in c)
    wire = {0: (0,)}
    wire.update({v: (1, (v-1)//2) for v in range(1, last_old+1)})
    positions = Counter()
    gate_tags, endpoints = [], {}
    paired = 0
    for block, (base, sheet) in zip(clause_gate_blocks(clauses), tags, strict=True):
        for j, (x, y, z, _) in enumerate(block):
            if z:
                wire[z] = (2, base, j)
            gate_tags.append((base, j))
            for m, w in enumerate((0, x, 0, y, z, z)):
                i = positions[w]
                positions[w] += 1
                if w == 0:
                    assert (i % side >= side//2) == bool(sheet)
                    i = min(i, reference_translate(i, side))
                key, value = (base, j, m), (wire[w], i)
                if key in endpoints:
                    assert value == endpoints[key]
                    paired += 1
                else:
                    endpoints[key] = value
    assert paired == len(endpoints)
    assert positions[0] == side**2
    hubs = sum((isqrt(n-1)+1)**2 for n in positions.values())
    return gate_tags, wire, endpoints, hubs


def wire_orbit_test(order, check_routing):
    side = 12*order
    batches = list(reference_batches(order))
    tags = [(j, sheet) for b in batches for sheet in (0, 1) for j in b]
    assert sorted(2*j+sheet for j, sheet in tags) == list(range(16*order*order))
    assert len(batches) == side
    inputs = []
    prior = prior_paths = None
    for yes in (True, False):
        original = ordinary_cover(order, 2, yes)
        printed = batched_cover(order, yes)
        assert printed == [original[2*j+sheet] for j, sheet in tags]
        for b in batches:
            assert sum(3+sum(x > 0 for x in original[2*j]) for j in b) == 3*order
            offsets = {}
            for j in b:
                for literal in original[2*j]:
                    name, offset = divmod(abs(literal)-1, 2)
                    assert offsets.setdefault(name, offset) == offset
        gates, _, current, hubs = gate_layout(printed, tags, side)
        paths = passive_paths(printed)
        if prior is not None:
            assert current == prior
            assert paths == prior_paths
        prior, prior_paths = current, paths
        inputs.append((len(gates), hubs))
    assert inputs[0] == inputs[1]
    m = 16*order*order
    gates, hubs = inputs[0]
    assert 2*gates == 7*m
    parity_rows = 496*gates + 624*hubs
    assert parity_rows <= 39920*m
    noise = Fraction(1, 76*2**123) + Fraction(8192, 2**256)
    gap = (Fraction(3, 16)-Fraction(2, 497))*m / (100*parity_rows) - noise
    assert gap > Fraction(2, 2**26)
    fixed = edges = None
    if check_routing:
        coarse = three_round_partition(*prior_paths)
        assert 4*sum(coarse.counts) == parity_rows
        controls = [three_round_partition(*passive_paths(old_formula(y))) for y in (True, False)]
        for d in (False, True):
            first = native_rounds([*controls, coarse, coarse], d, limit=3)
            assert all(a == b for _, _, a, b in first)
            small_yes, small_no, large_yes, large_no = first[-1]
            expected = (1745856, 1745920) if d else (26624, 26720)
            probes = [(v, large_yes[v], large_no[v]) for v in small_yes
                      if (small_yes[v], small_no[v]) == expected]
            assert probes
            if order == 32:
                assert probes == ([(47, 1668797088, 1668797088)] if d else [(40, 0, 0)])
            print("Default growing cover, decorated, class count and old probes on both inputs",
                  d, len(large_yes), probes, flush=True)
        colors = {(a, b): k for a, b, k in translated_links(side)}
        assert set(colors) == {(min(a,b), max(a,b)) for a,b in mgg_edges(side)}
        used = [0]*(side**2)
        fixed = 0
        for (a, b), k in colors.items():
            ta, tb = sorted((reference_translate(a, side), reference_translate(b, side)))
            assert colors[ta, tb] == k < 15
            assert (used[a] | used[b]) & (1 << k) == 0
            used[a] |= 1 << k
            used[b] |= 1 << k
            fixed += (a, b) == (ta, tb)
        assert fixed > 0
        edges = len(colors)
    return order, m, len(prior), hubs, parity_rows, edges, fixed, float(gap)


def module_certificate(lift, gate_tags, wire_tags, side):
    """Check each member's ordered group degrees against its proposed equitable cell."""
    coordinates = [[] for _ in range(lift.fibers)]
    modules = [(0, *tag, m) for tag in gate_tags for m in range(6)]
    for w, hubs in lift.hubs.items():
        for i in range(len(hubs)):
            pos = min(i, reference_translate(i, side)) if w == 0 else i
            modules.append((1, *wire_tags[w], pos))
    for tag, mod in zip(modules, lift.modules, strict=True):
        for shore, cells in enumerate(mod):
            for pos, v in enumerate(cells):
                coordinates[v].append((tag, shore, pos))
    raw = [tuple(sorted(entries)) for entries in coordinates]
    labels = {s: i for i, s in enumerate(sorted(set(raw)))}
    colors = [labels[s] for s in raw]
    rows = [tuple(colors[v] for v in g) for g, _ in lift.base]
    degree = [Counter() for _ in colors]
    for (g, _), key in zip(lift.base, rows):
        for j, v in enumerate(g):
            degree[v][j, key] += 1
    prototype = {}
    for label, val in zip(colors, degree):
        assert prototype.setdefault(label, val) == val
    return labels, Counter(colors), Counter(rows)


def complete_layout_control(executable):
    # Twelve single-row batches each of footprint six, with a folded 12-by-12 reference.
    tags = [(j,s) for j in range(12) for s in (0,1)]
    skeletons, certificates = [], []
    for variant in (0, 1):
        clauses = [(-(s+1), -(3+(s ^ (j % 2))), -(5+(s ^ (variant*(j == 0)))))
                   for j, s in tags]
        names, wires, _, hubs = gate_layout(clauses, tags, 12)
        lift = RobustMatchingLift(clauses, 13, reference_links=translated_links)
        assert sum(map(len, lift.hubs.values())) == hubs
        certificates.append(module_certificate(lift, names, wires, 12))
        skeletons.append(ParitySkeleton.from_lift(lift))
    assert certificates[0] == certificates[1]
    for d in (False, True):
        hist = fast_stable(executable, skeletons, d)
        populations = {2: 1, 4: 12, 8: 8142, 32: 437760, 64: 466944 if d else 291840, 128: 29184}
        assert hist == {(k, k): v for k, v in populations.items()}
        print("Folded-reference fixture, decorated, exact stable populations", d, hist, flush=True)
    return len(certificates[0][0]), len(certificates[0][2])


if __name__ == '__main__':
    with TemporaryDirectory(prefix='native-signed-color-') as work:
        exe = Path(work)/'refine'
        run(['c++', '-O2', '-std=c++17', str(Path(__file__).with_name(
            'stable_native_color_multiplicities.cpp')), '-o', str(exe)], check=True)
        print("Explicit literal clause and synchronous round comparisons", literal_controls(exe), flush=True)
        fixtures(exe)
        print("Complete folded fiber/group certificate", complete_layout_control(exe), flush=True)
    for h in (32, 64):
        print("Growing cover, old/gate/hub counts and thermal separation",
              wire_orbit_test(h, check_routing=h == 32), flush=True)
