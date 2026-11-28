"""Check printed gate graphs against literal rows and positive transfer matrices."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from random import Random

from check_physical_xor_parent_law import example
from interior_selector_marginal import W, bridge, mul, private
from known_parent_xor_gas import BITS, COLORS, ROWS, DispersedRing
from physical_xor_parent_law import DecodedGateBody, ParentStage, decode_gate_body, open_factor
from sampler_cut_mixtures import mgg_edges, xor_clauses


def body_fixture(n, edges, tables, repeat, coupling, seed):
    """Compile original ordered source clauses, then independently relabel and disperse."""
    rng = Random(seed)
    e = len(edges)
    if tables is None:
        source = list(xor_clauses(n, edges))
        tables = [(0, 1, 1, 0)] * e
    else:
        source = []
        for k, ((u, v), table) in enumerate(zip(edges, tables)):
            for a, b in ROWS:
                z = n + k + 1
                source.append((z if table[2*a+b] else -z,
                               -(u+1) if a else u+1, -(v+1) if b else v+1))
    side = 1 + isqrt(n + e + len(source) - 1)
    nsel = side**2
    sites = list(range(n+e+1, n+e+nsel+1))
    rng.shuffle(sites)
    gates = [max(sites)+i+1 for i in range(len(source))]
    rewards = [max(gates)+i+1 for i in range(nsel)]
    rows = [(t, -x) for x, t in enumerate(sites[:n+e], 1)] + list(zip(sites, (-r for r in rewards)))
    for t, g, (first, second, third) in zip(sites[n+e:], gates, source):
        for tv, ov in ROWS:
            bad_gate = 1 - (tv & (ov != (first > 0)))
            rows.append(tuple(-i if b else i for i, b in zip((t, abs(first), g), (tv, ov, bad_gate))))
        rows.append((-g, second, third))
    for a, b in mgg_edges(side):
        rows.extend([(-sites[a], sites[b]), (sites[a], -sites[b])] * coupling)
    rows = rows * repeat + [(sites[-1],)]
    names = list(range(max(rewards)+1))
    permutation = rng.sample(names[1:], len(names)-1)
    names[1:] = permutation
    printed = [tuple(names[abs(i)] if i > 0 else -names[-i] for i in rng.sample(row, len(row))) for row in rows]
    rng.shuffle(printed)
    outputs = {names[n+k+1]: ((names[u+1], names[v+1]), table)
               for k, ((u, v), table) in enumerate(zip(edges, tables))}
    return printed, outputs, [names[i+1] for i in range(n)]


def holds(row, bits):
    return int(any(bits[abs(v)] == (v > 0) for v in row))


def check_tables(body, outputs, rows, repeat):
    """Compare all isolated losses as polynomials, enumerating the literal gates."""
    valid = (1, 3, 4, 4, 3, 1)
    invalid = (0, 2, 6, 6, 2, 0)
    tested = 0
    for g, (group, labels) in enumerate(zip(body.stage.base.groups, body.work_ids)):
        if group.kind != "copy":
            continue
        parents, table = outputs[labels[0]]
        scope = tuple(body.parent_ids[i] for i in body.stage.reads[g])
        assert set(scope) == set(parents)
        packet = {tuple(sorted(rows[j])) for j, _ in body.stage.base.positions[g]}
        assert len(packet) == 21 and len(body.stage.base.positions[g]) == repeat*21
        for b, x, y, out in product(BITS, repeat=4):
            bits = dict.fromkeys((body.selector_ids[i] for i in group.sites), b)
            bits.update(zip(parents, (x, y)))
            bits[labels[0]] = out
            expected = table[2*x+y]
            assert group.table[2*bits[scope[0]]+bits[scope[1]]] == expected
            losses = Counter()
            for work in product(BITS, repeat=4):
                bits.update(zip(labels[1:], work))
                losses[sum(1-holds(row, bits) for row in packet)] += 1
            coefficients = invalid if b and out != expected else valid
            pin = out * (1-b)
            assert losses == Counter({pin+i: z for i, z in enumerate(coefficients) if z})
            tested += 1
    return tested


def check_neighborhoods(body, repeat, coupling):
    stage = body.stage
    ring = stage.base
    degrees = Counter(v for group, scope in zip(ring.groups, stage.reads) if group.kind == "copy" for v in scope)
    for i in stage.free:
        zone = stage.parent_zones[i]
        selectors = sum(v < ring.n for v in zone)
        assert selectors <= 5*degrees[i]+1 and len(zone)-selectors <= (42*degrees[i]+2)*repeat
    max_degree = max(degrees.values())
    joined = {}
    spacer_limit = 4*(42*max_degree+2)*repeat + max(84*repeat, (32*coupling+44)*repeat+2)
    for v, parents in enumerate(stage.by_vertex):
        assert len(parents) <= (2 if v < ring.n else 4)
        if parents not in joined:
            zone = frozenset().union(*(stage.parent_zones[i] for i in parents))
            joined[parents] = zone, sum(u < ring.n for u in zone)
        zone, s = joined[parents]
        extra = (ring.ports[v] | {v}) - zone
        ns = s + sum(u < ring.n for u in extra)
        assert ns <= 4*(5*max_degree+1)+13 and len(zone)+len(extra)-ns <= spacer_limit
    return len(stage.by_vertex), max_degree


def bridge_conditionals(body, rows, seed):
    """Freeze left colors and the exterior; sum the printed right colors and whole bridges."""
    rng = Random(seed)
    stage, ring = body.stage, body.stage.base
    named = {abs(x) for row in rows for x in row}
    bits = {x: rng.randrange(2) for x in named}
    left = [rng.randrange(3) for _ in rows]
    g = next(g for g, group in enumerate(ring.groups) if group.kind == "copy")
    targets = [*(body.parent_ids[i] for i in stage.reads[g]), *body.work_ids[g][:2]]
    affected = [j for j, row in enumerate(rows) if any(abs(lit) in targets for lit in row)]
    transfer = {(c, probe, demand): mul(private(c, probe), bridge(ring.spacer, demand))
                for c, probe, demand in product(BITS, repeat=3)}
    true_weights, collapsed = [], []
    for values in product(BITS, repeat=len(targets)):
        bits.update(zip(targets, values))
        tau = tuple(bits[x] for x in body.selector_ids)
        h = {i: bits[x] for i, x in enumerate(body.parent_ids)}
        tables = {}
        literal_mass = reduced_mass = 1
        for j in affected:
            row = rows[j]
            group, slot = ring.letters[j]
            probe, demand = len(row) == 1, int(j == ring.demand_after)
            x, z = left[j], left[(j+1) % len(left)]
            c = holds(row, bits)
            literal_mass *= transfer[c, probe, demand][x][z]
            if group not in tables:
                local = stage.parent_group(group, h)
                tables[group] = local.controls(tau, tuple(bits[i] for i in body.work_ids[group]))
            recovered = tables[group][slot]
            field = sum(private(recovered, probe)[x])
            marked = int(3*open_factor(recovered, x, z, demand))
            reduced_mass *= field*(W**(ring.spacer+1)-1 + marked)
        true_weights.append(literal_mass)
        collapsed.append(reduced_mass)
    assert collapsed == [w*W**len(affected) for w in true_weights]
    assert len(set(true_weights)) > 1
    completion = (tau, tuple(tuple(bits[i] for i in labels) for labels in body.work_ids), tuple(left))
    assert body.named_draw(tuple(bits[x] for x in body.parent_ids), completion) == (bits, tuple(left))
    return len(true_weights)


def shared_parent_marks(body, rows):
    """Two different output tails observe the same input across ordinary spacers."""
    ring, stage = body.stage.base, body.stage
    copies = [g for g, group in enumerate(ring.groups) if group.kind == "copy"]
    g, h = next((g, h) for g in copies for h in copies
                if len(set(stage.reads[g]).intersection(stage.reads[h])) == 1)
    common, = set(stage.reads[g]).intersection(stage.reads[h])
    tails = [next(j for j, slot in ring.positions[group] if slot == 5) for group in (g, h)]
    equal = [j for j, (group, _) in enumerate(ring.letters) if ring.groups[group].kind == "equality"][:2]
    moved = [tails[0], equal[0], tails[1], equal[1]]
    ordered = [row for j, row in enumerate(rows) if j not in moved] + [rows[j] for j in moved]
    checked = 0
    for pins in ({}, {body.parent_ids[common]: 0}):
        changed = decode_gate_body(ordered, 2, 0, pins=pins).stage
        n = changed.base.n
        u, v = n+len(rows)-4, n+len(rows)-2
        assert v not in changed.base.ports[u] and (v in changed.port(u)) == (not pins)
        for b in BITS:
            def weight(*marks):
                return changed.activity(b, frozenset(marks))
            a = 1-changed.probability_one(b)
            lam = changed.base.penalty
            gate_one = lam/(1+lam) if b else lam**2/(1+lam**2)
            difference = changed.theta**2*(F(2, 75)*gate_one)**2*a**3*(1-a)
            assert weight(u, v)-weight(u)*weight(v) == (0 if pins else difference)
            checked += 1
    return checked


def cycle_check(n, edges):
    """On the complete side-two graph compare clean product costs and a noisy cycle parity."""
    words = {tuple(h[u]^h[v] for u, v in edges) for h in product(BITS, repeat=n)}
    rank = n-1
    assert len(words) == 2**rank
    for bias in ([F(1, 2)]*len(edges), [F(1+(j % 3), 5) for j in range(len(edges))]):
        moment = sum(1/prod(p if bit else 1-p for p, bit in zip(bias, word)) for word in words) / len(words)**2
        assert moment >= 2**(len(edges)-rank)
        assert (moment == 2**(len(edges)-rank)) == all(p == F(1, 2) for p in bias)
    p = F(5, 17)
    length = 5
    marginal = sum(p**sum(err)*(1-p)**(length-sum(err))
                   for err in product(BITS, repeat=length) if sum(err) % 2 == 0)
    assert marginal == (1+(1-2*p)**length)/2


def finite_full_draw():
    fixture, reads = example(one_selector=True)
    ring = DispersedRing(1, fixture.groups, fixture.letters, fixture.demand_after, 2, fixture.penalty)
    stage = ParentStage(ring, reads, 2, {1: 1})
    labels = tuple((10, 11, 12, 13, 14) if group.kind == "copy" else (15,) if group.kind == "reward" else ()
                   for group in ring.groups)
    body = DecodedGateBody((20, 21), (1,), labels, stage)
    sampler, rng = body.prepare_sampler(), Random(773)
    for _ in range(6):
        bits, colors = sampler(rng)
        assert bits[21] == 1 and set(bits) == {1, 10, 11, 12, 13, 14, 15, 20, 21}
        assert len(colors) == len(ring.letters)*(ring.spacer+1) and set(colors) <= set(COLORS)


def main():
    cycle = [(i, (i+1) % 5) for i in range(5)]
    graphs = [(5, cycle, [(0, 1, 1, 0), (1, 0, 0, 1)]*2+[(1, 0, 0, 1)], 2, 2),
              (9, mgg_edges(3), None, 1, 2),
              (16, mgg_edges(4), list(product(BITS, repeat=4))*3, 1, 1),
              (67, [(0, v) for v in range(1, 67)], None, 1, 1)]
    total_patterns = total_hosts = total_masses = marked_pairs = 0
    for i, (n, edges, tables, repeat, coupling) in enumerate(graphs):
        rows, outputs, parents = body_fixture(n, edges, tables, repeat, coupling, 1133+i)
        decoded = decode_gate_body(rows, 2, len(rows)//3, demand_step=i % 2)
        assert set(decoded.parent_ids) == set(parents)
        total_patterns += check_tables(decoded, outputs, rows, repeat)
        total_masses += bridge_conditionals(decoded, rows, 337+i)
        if i < 2:
            marked_pairs += shared_parent_marks(decoded, rows)
        for pins in ({}, {parents[-1]: 1}):
            partial = decoded if not pins else decode_gate_body(rows, 2, 2, pins=pins)
            count, degree = check_neighborhoods(partial, repeat, coupling)
            if i == 3:
                assert degree == 66
            total_hosts += count
    assert F(177, 2**96)+(1436+F(2, 96))*7/(4800*W) < F(1, 480)
    assert F(1337, 2**96)+(11180+F(2, 96))/(700*W) < F(1, 64)
    cycle_check(4, mgg_edges(2))
    finite_full_draw()
    print(f"{total_patterns} exact output loss polynomials and {total_masses} physical conditional weights.")
    print(f"{total_hosts} weighted-neighborhood counts on a cycle, two Margulis graphs and a 66-output star.")
    print(f"{marked_pairs} exact shared-parent activity differences between distinct output packets.")
    print("Six end-to-end finite full draws, normalized cycle parity and two clean output moment checks.")


if __name__ == "__main__":
    main()
