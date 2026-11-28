"""Independent phase tables, physical pin normalizers, host counts and completed atom scores."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_physical_gate_graph import body_fixture, holds
from check_physical_xor_parent_law import example, native_coefficient
from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, DispersedRing, Group
from physical_xor_parent_law import ParentStage, parent_path
from xor_output_pin_resets import PathReference, PinnedOutputStage, SeparatorMixture, from_observed_private_clauses


def reference_checks():
    gate_words = transfers = 0
    for penalty in (F(1, 3), F(1, 2**96), F(2559, 2560)**2):
        a = (1+penalty)**3*(1+penalty**2)
        b = (1+penalty)**3*2*penalty
        for phase, x, h, j in product(BITS, repeat=4):
            copy = Group("copy", (0,)*5, (), (h, j))
            actual = sum(penalty**copy.controls((phase,), (x,)+gates).count(0)
                         for gates in product(BITS, repeat=4))
            expected = (a if x == h^j else b) if phase else a*penalty**x
            assert actual == expected
            gate_words += 16
    order = (2, 0, 3, 1)
    penalty = F(1, 5)
    for ds in product((-2, 0, 3), repeat=3):
        for pins in ({}, {0: 1}, {1: 1, 2: 0}):
            ref = PathReference(order, ds, penalty, pins)
            for phase in BITS:
                masses = {}
                for h in product(BITS, repeat=4):
                    if any(h[v] != x for v, x in pins.items()):
                        continue
                    value = penalty**sum(h) if not phase else prod(
                        (2*penalty/(1+penalty**2))**d for i, d in enumerate(ds)
                        if h[order[i]] != h[order[i+1]])
                    masses[h] = value
                assert sum(masses.values()) == ref.partition(phase)
                for v, w in product(BITS, repeat=2):
                    p = ref.probability(phase, (order[0], order[-1]), (v, w))
                    assert p == sum(m for h,m in masses.items() if (h[order[0]],h[order[-1]]) == (v,w))/sum(masses.values())
                    transfers += 1
                if phase and not pins:
                    alpha = prod((1-r)/(1+r) for r in ref.active_odds)
                    p00 = ref.probability(phase, (order[0], order[-1]), (0, 0))
                    assert 4*p00-1 == alpha
                    assert bool(alpha) == (len(ref.blocks()) == 1)
    return gate_words, transfers


def physical_marks():
    ring, reads = example()
    scale = (3*W)**len(ring.letters)
    count = 0
    for x, b in product(BITS, repeat=2):
        for pins in ({}, {1: 0}):
            stage = PinnedOutputStage(ParentStage(ring, reads, 2, pins), {0: x})
            for defects, marks in (((), ()), ((), (1,)), ((), (2,14)), ((2,), (1,)), ((5,6), ())):
                support = frozenset(defects) | {ring.n+j for j in marks}
                tau, opened = ring.objects(b, support)
                coefficient = native_coefficient(stage, tau, frozenset(opened))
                assert coefficient == stage.scale*scale*stage.reference(b)*stage.activity(b,support)
                count += 1
            if b and not pins:
                ratio = stage.path.active_odds[0]
                sites = [frozenset((5,)), frozenset((6,)), frozenset((5, 6))]
                first, second, both = [stage.activity(b, c) for c in sites]
                excess = ((1-ring.penalty)/(1+ring.penalty))**2 * (1-ratio)/(1+ratio)
                assert both == first*second*(1+excess)
                assert 6 in stage.port(5) and 6 not in stage.source.port(5)
    return count


def zone_checks():
    rng = Random(42133)
    k = 3
    selector_sites = list(range(400))
    rng.shuffle(selector_sites)
    start = parent_path(k, selector_sites[:121*k+1], 1, 1, 2)
    order = list(range(len(start.base.letters)))
    rng.shuffle(order)
    source = parent_path(k, selector_sites[:121*k+1], 1, 1, 2, order=order)
    n = source.base.n
    copies = [g for g, raw in enumerate(source.base.groups) if raw.kind == "copy"]
    checked = 0
    for middle in ({}, {copies[24+j]: j % 2 for j in range(24)}):
        observed = {g: int(j % 24 != 0) for j, g in enumerate(copies) if j//24 != 1} | middle
        stage = PinnedOutputStage(source, observed)
        assert set(stage.blocks) == {(0, 1),(2, 3)}
        unions = {}
        for v, touched in enumerate(stage.by_vertex):
            blocks = frozenset(stage.block_of[i] for i in touched)
            assert len(blocks) <= 4
            if blocks not in unions:
                union = frozenset().union(*(stage.parent_zones[block[0]] for block in blocks))
                unions[blocks] = union, sum(x < n for x in union)
            union, selectors = unions[blocks]
            extra = (stage.base.ports[v] | {v}) - union
            sel = selectors + sum(x < n for x in extra)
            assert sel <= 1461 and len(union)+len(extra)-sel <= 4*3028+84
            checked += 1
        for block in stage.blocks:
            zone = stage.parent_zones[block[0]]
            sel = sum(v < n for v in zone)
            assert sel <= 362 and len(zone)-sel <= 3028
        assert stage.with_parent_pins({0: 1}).blocks == ((1,), (2, 3))
    for q, threshold in ((2, F(1,32)), (21, F(1,8))):
        assert F(484*q+493, 2**96)+(4040*q+4116+F(2,96))/(700*W) < threshold
    return checked


def contiguous_fixture(copies):
    groups = [Group("parent", (0,), ((),), (0,)) for _ in BITS]
    reads = [(0,), (1,)]
    letters = [(0,0),(1,0)]
    for _ in range(copies):
        g = len(groups)
        groups.append(Group("copy", (0,)*5, tuple(product(BITS, repeat=5)), (0,0)))
        reads.append((0,1))
        letters.extend((g,slot) for slot in range(21))
    groups.extend([Group("reward", (0,), ((0,), (1,))), Group("probe",(0,), ((),))])
    reads.extend([(), ()])
    letters.extend([(len(groups)-2,0),(len(groups)-1,0)])
    ring = DispersedRing(1, groups, letters, len(letters)-1, 3, F(2559,2560), demand_step=1)
    return ParentStage(ring, reads, 2)


def trace_and_color_probability(ring, completion):
    tau, words, colors = completion
    controls = [g.controls(tau, w) for g,w in zip(ring.groups, words)]
    left_masses, hidden = [], F(1)
    for j, (g, slot) in enumerate(ring.letters):
        c = controls[g][slot]
        d = int(j == ring.demand_after)
        raw = private(c, ring.groups[g].kind == "probe")
        whole = [[z//3 for z in row] for row in bridge(ring.spacer,d)]
        left_masses.append(mul(raw, whole))
        start = j*(ring.spacer+1)
        u, v = colors[start:start+2]
        z = colors[(start+ring.spacer+1) % len(colors)]
        value = raw[u][v]
        for t in range(ring.spacer):
            y = colors[(start+t+2) % len(colors)]
            value *= A+int((v-y-d*int(t == ring.demand_step)) % 3 == 0)
            v = y
        hidden *= F(value, left_masses[-1][u][z])
    trace = trace_chain(left_masses)
    left = [colors[j*(ring.spacer+1)] for j in range(len(ring.letters))]
    left_weight = prod(m[left[j]][left[(j+1) % len(left)]] for j,m in enumerate(left_masses))
    return trace, F(left_weight,trace)*hidden


def normalized_checks():
    rng = Random(61287)
    source = contiguous_fixture(1)
    cases = draws = 0
    for x in BITS:
        stage = PinnedOutputStage(source, {2: x})
        # Independent native trace enumerates the selector and every four-gate/output word.
        mass = {h: stage.fixed_parents(h).exact_count() for h in product(BITS, repeat=2)}
        total = sum(mass.values())
        assert stage.count_interval(F(1,5)) == (total,total)
        split = SeparatorMixture(stage, max_block=1)
        assert len(split.separators) == 1 and split.count_interval(F(1,5)) == (total,total)
        branch_draw = split.prepare_sampler()
        assert all(branch_draw(rng) in mass for _ in range(3))
        for h in mass:
            assert stage.parent_probability(dict(enumerate(h)), F(1,5)) == (F(mass[h],total),)*2
            cases += 1
        parent_draw = stage.prepare_sampler()
        for _ in range(5):
            h = parent_draw(rng)
            ring = stage.fixed_parents(h)
            completion = ring.prepare_sampler()(rng)
            trace, colors = trace_and_color_probability(ring, completion)
            conditional = F(mass[h],total)*F(trace,mass[h])*colors
            assert completion[1][2][0] == x and stage.atom_probability(h,completion,F(1,3)) == (conditional,)*2
            draws += 1

    source = contiguous_fixture(24)
    observed = {2+j: int(j != 0) for j in range(24)}
    rare = PinnedOutputStage(source, observed)
    total = rare.exact_count()
    unpinned = PinnedOutputStage(source, {}).exact_count()
    assert 0 < F(total,unpinned) < F(1, 2**23)
    all_parent_mass = {h: rare.with_parent_pins(dict(enumerate(h))).exact_count() for h in product(BITS,repeat=2)}
    assert sum(all_parent_mass.values()) == total
    h = rare.prepare_sampler()(rng)
    ring = rare.fixed_parents(h)
    completion = ring.prepare_sampler()(rng)
    trace, pc = trace_and_color_probability(ring, completion)
    assert all(completion[1][g][0] == x for g,x in observed.items())
    assert rare.atom_probability(h,completion,F(1,3)) == (F(trace,total)*pc,)*2
    return cases+4, draws+1


def printed_checks():
    edges = [(v,v+1) for v in range(3) for _ in range(24)]
    rows, outputs, parents = body_fixture(4, edges, None, 1, 1, 7123)
    per_edge = {frozenset((parents[v], parents[v+1])): [] for v in range(3)}
    for name, (ends, _) in outputs.items():
        per_edge[frozenset(ends)].append(name)
    pins = {}
    for i in (0,2):
        group = per_edge[frozenset((parents[i],parents[i+1]))]
        pins.update({v: int(j!=0) for j, v in enumerate(sorted(group))})
    named = from_observed_private_clauses(rows, 3, 23, pins, {parents[0]: 1}, demand_step=1)
    stage = named.stage
    assert sorted(map(len,stage.blocks)) == [1,2]
    rng = Random(61544)
    checked = 0
    for _ in range(4):
        h = tuple(1 if v == parents[0] else rng.randrange(2) for v in named.parent_ids)
        fixed = stage.fixed_parents(h)
        tau = tuple(rng.randrange(2) for _ in range(fixed.n))
        words = tuple(rng.choice(group.words) for group in fixed.groups)
        bits, _ = named.named_draw(h, (tau,words,()))
        assert all(bits[v] == x for v,x in pins.items())
        controls = [g.controls(tau, w) for g,w in zip(fixed.groups,words)]
        for row, (g, slot) in zip(rows, fixed.letters):
            assert holds(row,bits) == controls[g][slot]
            checked += 1
    return checked


def product_bound():
    # Rational upper bounds for the square of the pair affinity and for the physical cost envelope.
    penalty = F(1,2**96)
    odds = 2*penalty/(1+penalty**2)
    wrong = odds**22
    affinity_sq = (1+odds**11)**2/(2*(1+wrong))
    assert affinity_sq < F(501,1000)
    # exp(.006) <= 1/(1-.006) and the physical prefactor is bounded by exp(.006*m).
    assert affinity_sq/(1-F(6,1000)) < F(10,19)
    assert 280*(penalty+F(1,50000)) < F(6,1000)
    assert 2*penalty**22 < affinity_sq
    # Independent fair-parent marginals on each pair give C=2(1+r^2)/(1+r)^2.
    for r in (F(1,1000),F(1,8),F(1),F(8)):
        law = [F(r if i != j else 1,2*(1+r)) for i,j in product(BITS, repeat=2)]
        assert 4*sum(p*p for p in law) == 2*(1+r*r)/(1+r)**2


if __name__ == "__main__":
    gates, transfers = reference_checks()
    print(f"{gates} native gate words and {transfers} exact endpoint probabilities.",flush=True)
    marks = physical_marks()
    zones = zone_checks()
    print(f"{marks} literal dispersed chart coefficients and {zones} reset-aware host neighborhoods.",flush=True)
    cases, draws = normalized_checks()
    print(f"{cases} parent counts and {draws} fully scored physical draws with all spacer colors.")
    print("The 23-one, one-zero observation had probability below 2^-23 in the literal 24-copy control.")
    product_bound()
    print(f"{printed_checks()} named printed controls, six separator-mixture draws and the product-law rate bound passed.")
