"""Literal private-right elimination, shared-parent transfers, prefix and sampling controls."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random

from check_passive_packet_sample import components
from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, ROWS, DispersedRing, Group, conditional_probability_interval
from physical_xor_parent_law import ParentStage, from_private_clauses, open_factor, parent_path


def local_matrix_checks():
    checked = 0
    for k, demand, c, probe in product(range(1, 5), COLORS, BITS, BITS):
        native = mul(private(c, probe), bridge(k, demand))
        kappa, theta = F(3, W**k-1), F(3, W**(k+1)-1)
        assert kappa/(W+A*kappa) == theta < kappa/W
        for u, z in product(COLORS, repeat=2):
            left = sum(private(c, probe)[u])
            rhs = left*F(W**(k+1)-1, 3*W)*(1+theta*open_factor(c, u, z, demand))
            assert rhs == F(native[u][z], 3)
            checked += 1
    return checked


def example(one_selector=False):
    """Two free parents and four output-first native XOR clauses on dispersed letters."""
    n = 1 if one_selector else 8
    sites = (0,)*5 if one_selector else (0, 1, 2, 3, 4)
    groups = [Group("copy", sites, tuple(product(BITS, repeat=5)), (0, 0))]
    reads = [(0, 1)]
    letters = [(0, slot) for slot in range(21) for _ in range(2)]
    Random(2337).shuffle(letters)
    for i in (0, 1, 1, 0):
        groups.append(Group("parent", ((5+i) % n,), ((),), (0,)))
        reads.append((i,))
        letters.insert(3+(len(groups)*7) % 34, (len(groups)-1, 0))
    for u, v in ((0, 5 % n), (5 % n, 0)):
        groups.append(Group("equality", (u, v), ((),)))
        reads.append(())
        letters.append((len(groups)-1, 0))
    groups.append(Group("reward", (0,), ((0,), (1,))))
    reads.append(())
    letters[1:1] = [(len(groups)-1, 0)]*2
    groups.append(Group("probe", ((n-1),), ((),)))
    reads.append(())
    letters.append((len(groups)-1, 0))
    return DispersedRing(n, groups, letters, len(letters)-1, 1, F(2559, 2560)**2), tuple(reads)


@cache
def native_term(c, probe, demand, k, kind):
    edge = private(c, probe)
    native = [[W*x for x in row] for row in mul(edge, bridge(k, demand))]
    closed = [[sum(row)*(W**(k+1)-1)]*3 for row in edge]
    if kind == "both":
        return native
    if kind == "closed":
        return closed
    return [[native[x][y]-closed[x][y] for y in COLORS] for x in COLORS]


def native_coefficient(stage, tau, opened=None):
    """Use physical matrix subtraction for the marked coefficient, at scale (3W)^M."""
    total = 0
    ring = stage.base
    free = sorted(stage.free)
    kinds = ["both" if opened is None else "open" if j in opened else "closed"
             for j in range(len(ring.letters))]
    for parent_bits in product(BITS, repeat=len(free)):
        h = {**stage.pins, **dict(zip(free, parent_bits))}
        groups = [stage.parent_group(g, h) for g in range(len(ring.groups))]
        options = [[g.controls(tau, word) for word in g.words] for g in groups]
        for controls in product(*options):
            matrices = [native_term(controls[g][s], groups[g].kind == "probe", int(j == ring.demand_after),
                                    ring.spacer, kinds[j]) for j, (g, s) in enumerate(ring.letters)]
            total += trace_chain(matrices)
    return total


def marked_checks():
    ring, reads = example()
    n, length = ring.n, len(ring.letters)
    shift = ring.demand_after
    scale = (W**(ring.spacer+1)-1)**length
    controls = normalized = 0
    for pins in ({}, {0: 0}, {1: 1}, {0: 1, 1: 0}):
        stage = ParentStage(ring, reads, 2, pins)
        for b in BITS:
            empty = stage.reference(b)
            for flipped, opened in (((), ()), ((0,), ()), ((5,), (1,)), ((2,), (shift,)),
                                    ((0, 6), (0, shift)), ((4,), (4, 9))):
                support = frozenset(flipped) | {n+j for j in opened}
                tau, _ = ring.objects(b, support)
                actual = native_coefficient(stage, tau, set(opened))
                calculated = stage.activity(b, support)
                assert calculated * empty * scale == actual
                ports = [stage.port(v) for v in range(len(ring.ports))]
                factors = components(ports, support)
                assert calculated == prod(stage.activity(b, c) for c in factors)
                controls += 1
            if len(pins) < 2:
                i = min(stage.free)
                children = [ParentStage(ring, reads, 2, {**pins, i: h}) for h in BITS]
                support = frozenset((2, n+shift))
                assert sum(c.reference(b)*c.activity(b, support) for c in children) == empty*stage.activity(b, support)
                normalized += 1
    return controls, normalized


def common_parent_control():
    # Two separated raw pin repetitions of one free parent supply the marked letters.
    pin = Group("parent", (0,), ((),), (0,))
    true = Group("equality", (0, 0), ((),))
    groups = [pin, true, true, pin, true, Group("probe", (0,), ((),))]
    reads = ((0,), (), (), (0,), (), ())
    ring = DispersedRing(1, groups, tuple((g, 0) for g in range(6)), 5, 1, F(2559, 2560)**2)
    stage = ParentStage(ring, reads, 1)
    v, w = 1, 4
    assert w not in ring.ports[v] and w in stage.port(v)
    first, second, both = [stage.activity(0, frozenset(c)) for c in ((v,), (w,), (v, w))]
    p = stage.probability_one(0)
    assert both-first*second == stage.theta**2 * p*(1-p)*F(2, 75)**2 > 0
    for value in BITS:
        fixed = ParentStage(ring, reads, 1, {0: value})
        g = lambda c: fixed.activity(0, frozenset(c))
        assert w not in fixed.port(v) and g((v, w)) == g((v,))*g((w,))
    return 3


def load_checks():
    rng = Random(67971)
    total = high_load = 0
    for k, rep, j in ((2, 1, 1), (3, 1, 4)):
        side = 16 if k == 2 else 20
        sites = list(range(side**2))
        rng.shuffle(sites)
        canonical = parent_path(k, sites[:121*k+1], rep, j, 2)
        order = list(range(len(canonical.base.letters)))
        rng.shuffle(order)
        for mask in ({}, {1: 1}):
            stage = parent_path(k, sites[:121*k+1], rep, j, 2, order=order, pins=mask)
            n = stage.base.n
            read_copies = Counter(v for group, scope in zip(stage.base.groups, stage.reads)
                                  if group.kind == "copy" for v in scope)
            for i in stage.free:
                assert read_copies[i] == (24 if i in (0, k) else 48)
                high_load += read_copies[i] == 48
                zone = stage.parent_zones[i]
                selector_count = sum(u < n for u in zone)
                assert selector_count <= 241 and len(zone)-selector_count <= 2018*rep
            # Count the extra parent-clique union once per combination of parents.
            union_cache = {}
            for v, seed_parents in enumerate(stage.by_vertex):
                assert len(seed_parents) <= 4
                if seed_parents not in union_cache:
                    joined = frozenset().union(*(stage.parent_zones[i] for i in seed_parents))
                    union_cache[seed_parents] = joined, sum(x < n for x in joined)
                joined, base_selectors = union_cache[seed_parents]
                extra = (stage.base.ports[v] | {v}) - joined
                selectors = base_selectors + sum(x < n for x in extra)
                spacers = len(joined)+len(extra)-selectors
                assert selectors <= 977 and spacers <= 8072*rep + max(84*rep, (32*j+44)*rep+2)
                total += 1
    assert F(977, 2**96) + (8156+F(2, 96)) / (700*W) < F(1, 64)
    return total, high_load


def exact_parents():
    ring, reads = example(one_selector=True)
    factory = lambda pins: ParentStage(ring, reads, 2, pins)
    m = len(ring.letters)
    masses = {h: sum(native_coefficient(factory(dict(enumerate(h))), (b,)) for b in BITS) // (3*W)**m
              for h in ROWS}
    cases = draws = 0
    rng = Random(2169)
    for mask in product((None, 0, 1), repeat=2):
        pins = {i: x for i, x in enumerate(mask) if x is not None}
        compatible = {w for w in ROWS if all(w[i] == x for i, x in pins.items())}
        total = sum(masses[w] for w in compatible)
        stage = factory(pins)
        assert stage.count_interval(F(1, 7)) == (total, total)
        for h in compatible:
            interval = conditional_probability_interval(factory, pins, dict(enumerate(h)), F(1, 12))
            assert interval == (F(masses[h], total),)*2
            cases += 1
        sampler = stage.prepare_sampler()
        observed = {sampler(rng) for _ in range(12)}
        assert observed <= compatible and observed
        draws += 12
    return cases, draws


def printed_checks():
    rng = Random(8353)
    sites = list(range(144))
    rng.shuffle(sites)
    first = parent_path(1, sites[:122], 1, 1, 2)
    order = list(range(len(first.base.letters)))
    rng.shuffle(order)
    original = parent_path(1, sites[:122], 1, 1, 2, order=order, demand_after=17)
    ring = original.base
    names = list(range(101, 30101))
    rng.shuffle(names)
    selectors = [names.pop() for _ in range(ring.n)]
    parents = [names.pop() for _ in range(2)]
    rows = []
    for g, group in enumerate(ring.groups):
        t = selectors[group.sites[0]]
        if group.kind == "copy":
            o = names.pop()
            h0, h1 = [parents[i] for i in original.reads[g]]
            body = [(t, -o)]
            for (a, b), site in zip(ROWS, group.sites[1:]):
                aux = names.pop()
                for tv, guard in ROWS:
                    forbidden = (tv, (a ^ b) ^ guard, 1-(tv & guard))
                    body.append(tuple(-v if bit else v for v, bit in zip((selectors[site], o, aux), forbidden)))
                body.append((-aux, -h0 if a else h0, -h1 if b else h1))
        elif group.kind == "parent":
            body = [(t, -parents[original.reads[g][0]])]
        elif group.kind == "reward":
            body = [(t, -names.pop())]
        elif group.kind == "equality":
            body = [(-t, selectors[group.sites[1]])]
        else:
            body = [(t,)]
        rows.append(body)
    printed = [tuple(rng.sample(rows[g][s], len(rows[g][s]))) for g, s in ring.letters]
    ids, parsed = from_private_clauses(printed, 2, 17, pins={parents[1]: 1})
    assert ids == tuple(sorted(parents))
    assert parsed.pins == {ids.index(parents[1]): 1}
    # Map each parsed local word back to its actual named output, gate and reward.
    labels = {}
    parent_names = set(parents)
    for (g, slot), clause in zip(parsed.base.letters, printed):
        group = parsed.base.groups[g]
        if group.kind in ("copy", "reward") and slot == 0:
            labels[g, 0] = -min(clause)
        if group.kind == "copy" and slot > 0 and (slot-1) % 5 == 4:
            labels[g, 1+(slot-1)//5], = (abs(x) for x in clause if abs(x) not in parent_names)
    variables = {abs(lit) for row in printed for lit in row}
    tested = 0
    for _ in range(8):
        bits = {v: rng.randrange(2) for v in variables}
        bits[parents[1]] = 1
        tau = tuple(bits[v] for v in sorted(selectors))
        fixed = parsed.fixed_parents(tuple(bits[i] for i in ids))
        control_tables = []
        for g, group in enumerate(fixed.groups):
            arity = {"copy": 5, "reward": 1}.get(group.kind, 0)
            word = tuple(bits[labels[g, i]] for i in range(arity))
            control_tables.append(group.controls(tau, word))
        for (g, slot), row in zip(fixed.letters, printed):
            assert control_tables[g][slot] == any(bits[abs(lit)] == (lit > 0) for lit in row)
            tested += 1
    return tested


if __name__ == "__main__":
    print(f"{local_matrix_checks()} microscopic entrywise identities for private-right elimination.")
    entries, additivity = marked_checks()
    print(f"{entries} dispersed native chart coefficients and {additivity} pinned-parent splits.")
    print(f"{common_parent_control()} shared-parent covariance and pinning controls.")
    hosts, load = load_checks()
    print(f"{hosts} parent-aware host neighborhoods, including {load} free 48-copy parent checks.")
    ratios, draws = exact_parents()
    print(f"{ratios} exact child-word ratios on nine pin masks and {draws} complete parent draws.")
    print(f"{printed_checks()} literal truth comparisons after decoding a permuted printed body.")
