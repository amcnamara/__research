"""Compare three-lead factors and coupled native updates with literal Fano cube rows."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt
from random import Random

from check_cubic_fano_port_marginal import check_random_maps
from check_thermal_fano_released_ports import native_star
from gram_on_a_linear_nae_core import copy
from shared_fano_nae_exteriors import fails, wire_packets
from three_lead_native_fano_junctions import BITS, JunctionNetwork


T = F(1, 64)
TRIPLES = tuple(product(BITS, repeat=3))


def printed_network(n, signed=False, heterogeneous=False, pin_leads=False, junction_ones=None,
                    links=None, body_changes=None):
    rng = Random(23017+n)
    offsets = (0, 1, 2) if n == 4 else (0, 1, 3)
    if links is None:
        links = [((n+i, (4, 4, 5)[j]), ((i+s)%n, 4+j), rng.choice((-1, 1)) if signed else 1)
                 for i in range(n) for j, s in enumerate(offsets)]
    rows = wire_packets(2*n, links)
    ports = [137*i+copy(1, 0) for i in range(2*n)]
    groups, touches, degree, body = native_star(rows, set(ports))
    fixed = dict.fromkeys(body-set(ports), 0)
    pins = {v: rng.randrange(2) for v in degree if degree[v] == 1}
    for i, p in enumerate(ports):
        fixed[137*i+copy(4, 0)] = 1
        if i >= n:
            for j in (copy(1, 2), copy(1, 3), copy(3, 0)):
                fixed[137*i+j] = 1
            for packet in groups[p]:
                private = [x for x in packet.outside if degree[x] == 1]
                for x in private:
                    pins.pop(x)
                values = (0, 1)
                if len(private) == 4:
                    ones = 2 if junction_ones is None else junction_ones[i-n]
                    values = (0,) * (4-ones) + (1,) * ones
                pins.update(zip(private, values))
            continue
        assert [sum(fails(r, fixed | {p: b}) for r in touches[p]) for b in BITS] == [1, 0]
        for packet in groups[p]:
            x, = (v for v in packet.outside if degree[v] == 2)
            pair = [set(map(abs, row))-{p} for row in rows if p in map(abs, row)
                    and len(set(packet.outside).intersection(map(abs, row))) == 2]
            companion, = next(s for s in pair if x in s)-{x}
            z, w = sorted(next(s for s in pair if x not in s))
            pins.update({companion: 1, z: 0, w: 1})
            if heterogeneous:
                for v in (companion, z, w):
                    if rng.randrange(3):
                        pins[v] = rng.randrange(2)
                    else:
                        del pins[v]
    if pin_leads:
        pins.update({v: rng.randrange(2) for j, v in enumerate(sorted(degree))
                     if degree[v] == 2 and j%4 == 0})
    fixed.update(body_changes or {})
    if signed:
        # Relabel every literal, including the incidence signs, independently of row order.
        sites = sorted(body | degree.keys())
        labels = sites.copy()
        rng.shuffle(labels)
        gauge = {v: rng.choice((-1, 1))*w for v, w in zip(sites, labels)}
        rows = [tuple(gauge[abs(x)]*(1 if x > 0 else -1) for x in row) for row in rows]
        rng.shuffle(rows)
        fixed = {abs(gauge[v]): b ^ (gauge[v] < 0) for v, b in fixed.items()}
        pins = {abs(gauge[v]): b ^ (gauge[v] < 0) for v, b in pins.items()}
    return rows, JunctionNetwork(rows, fixed, pins, T)


def balanced_h(x, y, z, t=T):
    if x != y:
        return 3+t
    return 2+t+t*t if x == z else 1+3*t


def influence_checks():
    a, b, c = balanced_h(0, 0, 0), balanced_h(0, 0, 1), balanced_h(1, 0, 0)
    strong, weak = F(35, 100), F(163, 1000)
    assert c*c*(1-strong)**2 < a*b*(1+strong)**2
    assert a*(1-weak)**2 < b*(1+weak)**2
    assert 3*F(49, 81)*(strong+weak) < F(14, 15)
    for den in (84, 85):
        t = F(1, den)
        a0, b0, c0 = balanced_h(0, 0, 0, t), balanced_h(0, 0, 1, t), balanced_h(0, 1, 0, t)
        scale = 1 << 32
        def enclosure(x):
            k = isqrt((x*scale**2).__floor__())
            return F(k, scale), F(k+1, scale)
        intervals = [enclosure(x) for x in (t, a0*b0/c0**2, b0/a0)]
        r, s, w = [tuple((1-x)/(1+x) for x in pair) for pair in intervals]
        if den == 84:
            assert 3*r[0]**2*(s[0]+w[0]) < F(9998, 10000)
            cavity_lower = 2 * r[1]**2 * (s[1] + w[1])
            cavity_upper = 2 * r[0]**2 * (s[0] + w[0])
            assert F(5, 8) < cavity_lower <= cavity_upper < F(2, 3)
        else:
            assert 3*r[1]**2*(s[1]+w[1]) > 1
    count = 0
    for i, j, h in permutations(range(3)):
        for gauge in TRIPLES:
            for u, v in ((0, 1), (1, 0), (1, 1), (1, 31), (17, 43)):
                table = {}
                for x, y in product(BITS, repeat=2):
                    total = 0
                    for z, weight in zip(BITS, (u, v)):
                        bits = list(gauge)
                        bits[i] ^= x
                        bits[j] ^= y
                        bits[h] ^= z
                        total += weight*balanced_h(*bits)
                    table[x, y] = total
                cross = table[0, 0]*table[1, 1]/(table[0, 1]*table[1, 0])
                lower = a*b/c**2 if h == 2 else b/a
                assert lower <= cross <= 1/lower
                count += 1
    return count


def local_literal(rows, model, junction):
    packets = list(junction.star.group)+[ends[0].packet for ends in junction.ends]
    pairs = {frozenset(c) for packet in packets for c in combinations(packet.outside, 2)}
    selected = [r for r in rows if junction.star.port in map(abs, r) or
                any(frozenset(c) in pairs for c in combinations(map(abs, r), 2))]
    assert len(selected) == 44
    free = sorted({x for packet in packets for x in packet.outside if x not in model.pins}
                  | {junction.star.port})
    # Make an independent literal mask for each monochromatic color of an original NAE row.
    fixed = model.fixed | model.pins
    powers = [T**i for i in range(45)]
    absolute = {}
    for bits in TRIPLES:
        boundary = fixed | dict(zip(junction.ports, bits))
        masks = []
        for r in selected:
            for color in BITS:
                if any(boundary[abs(x)] ^ (x < 0) != color for x in r if abs(x) in boundary):
                    continue
                lanes = [(free.index(abs(x)), color ^ (x < 0)) for x in r if abs(x) not in boundary]
                masks.append((sum(1 << i for i, _ in lanes), sum(b << i for i, b in lanes)))
        histogram = Counter(sum(word & mask == value for mask, value in masks)
                            for word in range(1 << len(free)))
        absolute[bits] = sum(count*powers[d] for d, count in histogram.items())
    assert absolute == junction.table
    return len(TRIPLES) << len(free)


def atom(rows, model, word):
    assert model.fixed.items() <= word.items() and model.pins.items() <= word.items()
    assert word.keys() == {abs(x) for r in rows for x in r}
    value = model.weight(word)
    fillings = model.ordinary.copy()
    for f in model.junctions:
        key = f.key(word)
        boundary = {v: word[v] for v in f.star.scope}
        value *= f.weights[key][f.boundaries.index(boundary)]/f.table[key]
        port = word[f.star.port]
        weights = f.star.port_weights(f.star.keys(word))
        value *= weights[port]/sum(weights)
        fillings.extend(f.star.fillings[port])
        fillings.extend(pair[b] for pair, b in zip(f.ends, key))
    for filling in fillings:
        key = tuple(word[v] for v in filling.contacts)
        bits = tuple(word[v] for v in filling.packet.outside)
        value *= dict(filling.options[key])[bits]/filling.sums[key]
    assert value == T**sum(fails(row, word) for row in rows)


def tree_intervals(model, depth=6):
    """Enclose all leaf conditions on each directed edge of the unfolded incidence tree."""
    scale = 1 << 52
    touching = {v: [f for f in model.junctions if v in f.ports] for v in model.ports}
    current = {(v, f): (F(0), F(1)) for v, fs in touching.items() for f in fs}
    last, checks = None, 0
    for _ in range(depth):
        after = {}
        for v, parent in current:
            odds = [model.fields[v][1]/model.fields[v][0]]*2
            for f in touching[v]:
                if f is parent:
                    continue
                children = [u for u in f.ports if u != v]
                ratios = []
                for a, b in product(*(current[u, f] for u in children)):
                    z = [F(0), F(0)]
                    for x, y in product(BITS, repeat=2):
                        p = (a if x else 1-a)*(b if y else 1-b)
                        word = dict(zip(children, (x, y)))
                        for center in BITS:
                            word[v] = center
                            z[center] += p*f.table[f.key(word)]
                    ratios.append(z[1]/z[0])
                odds[0] *= min(ratios)
                odds[1] *= max(ratios)
                checks += len(ratios)
            lo, hi = (r/(1+r) for r in odds)
            after[v, parent] = (F((scale*lo).__floor__(), scale), F((scale*hi).__ceil__(), scale))
        width = max(hi*(1-lo)/(lo*(1-hi)) for lo, hi in after.values())
        if last is not None:
            # A small additive outward-rounding allowance in the multiplicative width.
            assert width**8 <= last**5+F(1, 10**7)
        last, current = width, after
    return checks


def cube_checks():
    rng = Random(3906)
    maps = words = atoms = entries = rows_seen = tree = 0
    for n, signed, hetero, pin in ((4, False, False, False), (4, True, True, True),
                                   (7, True, True, False)):
        rows, model = printed_network(n, signed, hetero, pin)
        rows_seen += len(rows)
        assert len(model.junctions) == len(model.ports) == n
        assert model.alpha < F(14, 15)
        tree += tree_intervals(model)
        if n == 4:
            assert all(len(x[0]) == 3 for x in model.updates.values())
            maps += check_random_maps(model)
            for f in model.junctions:
                words += local_literal(rows, model, f)
        target = {bits: model.weight(dict(zip(model.ports, bits))) for bits in product(BITS, repeat=n)}
        assert sum(target.values()) == model.relative_partition(F(1, 8), F(1, 16), rng)
        for bits, mass in target.items():
            state = dict(zip(model.ports, bits))
            for j, v in enumerate(model.ports):
                ns, den, thresholds = model.updates[v]
                opposite = target[bits[:j]+(1-bits[j],)+bits[j+1:]]
                assert F(thresholds[tuple(state[u] for u in ns)], den) == (
                    mass if bits[j] else opposite)/(mass+opposite)
                entries += 1
        for pins in ({}, {model.ports[0]: 1}, dict.fromkeys(model.ports, 0)):
            w = model.sample(rng, pins)
            assert pins.items() <= w.items()
            atom(rows, model, w)
            atoms += 1
    return rows_seen, words, maps, entries, tree, atoms


if __name__ == "__main__":
    print("Signed pair slices and exact response bounds", influence_checks(), flush=True)
    print("Printed rows, hidden words, common maps, binary conditionals, tree corners and full atoms",
          cube_checks(), flush=True)
