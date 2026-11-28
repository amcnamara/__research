"""Check the dispersed port reduction on literal 228-row signed Fano blocks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_thermal_fano_released_ports import native_star
from cubic_fano_port_marginal import CubicPortLaw
from gram_on_a_linear_nae_core import copy
from shared_fano_nae_exteriors import fails, wire_packets
from thermal_fano_released_ports import BITS, ternary_products


def pinned_graph(n, edges, matching, signs, pin_ordinary=True):
    """Use matching packets, or a uniform companion and shifted body field with matching=None."""
    uniform = matching is None
    matching = set() if uniform else {frozenset(edge) for edge in matching}
    slots = [iter((4, 5, 6) if uniform else (5, 6)) for _ in range(n)]
    connections = []
    for (u, v), sign in zip(edges, signs):
        if frozenset((u, v)) in matching:
            a = b = 4
        else:
            a, b = next(slots[u]), next(slots[v])
        connections.append(((u, a), (v, b), sign))
    rows = wire_packets(n, connections)
    released = [137*i+copy(1, 0) for i in range(n)]
    groups, body_rows, degree, body = native_star(rows, set(released))
    fixed = dict.fromkeys(body-set(released), 0)
    for i in range(n):
        for j in ((4,) if uniform else (3, 4)):
            fixed[137*i+copy(j, 0)] = 1
    active = {v for packets in groups.values() for p in packets for v in p.outside}
    pins = {v: v % 2 for v in degree.keys()-active} if pin_ordinary else {}
    ends = {}
    for i, v in enumerate(released):
        losses = tuple(sum(fails(r, fixed | {v: b}) for r in body_rows[v]) for b in BITS)
        assert losses == ((1, 0) if uniform else (0, 0))
        for p in groups[v]:
            x, = (u for u in p.outside if degree[u] == 2)
            ends.setdefault(x, []).append(i)
    for i, v in enumerate(released):
        for p in groups[v]:
            x, = (u for u in p.outside if degree[u] == 2)
            local = [tuple(map(abs, r)) for r in rows if v in map(abs, r)
                     and any(z in p.outside for z in map(abs, r))]
            at_x, = (r for r in local if x in r)
            other, = (r for r in local if x not in r)
            companion, = set(at_x)-{v, x}
            z, w = sorted(set(other)-{v})
            pins.update({companion: int(frozenset(ends[x]) not in matching), z: 0, w: 1})
    return rows, fixed, pins


def packet_matrices(t):
    matrices = []
    for q, r in product(BITS, repeat=2):
        for pins in product((None, 0, 1), repeat=3):
            table = []
            for p, x in product(BITS, repeat=2):
                total = 0
                for y, z, w in product(BITS, repeat=3):
                    if any(a is not None and a != b for a, b in zip(pins, (y, z, w))):
                        continue
                    local = ((p,x,y), (p,z,w), (q,x,z), (q,y,w), (r,x,w), (r,y,z))
                    total += t**sum(a == b == c for a, b, c in local)
                table.append(total)
            matrices.append((table[:2], table[2:]))
    return matrices


def series_checks(t):
    tables = packet_matrices(t)
    bound = (1+t)**2/(4*t)
    count = equal = 0
    for a, b, sign in product(tables, tables, BITS):
        w = [[sum(a[i][x]*b[j][x^sign] for x in BITS) for j in BITS] for i in BITS]
        cross = (w[0][0]*w[1][1])/(w[0][1]*w[1][0])
        assert 1/bound <= cross <= bound
        equal += int(cross in (1/bound, bound))
        count += 1
    assert equal > 0
    return count, equal


def check_random_maps(law):
    checks = 0
    for v, (ns, den, thresholds) in law.updates.items():
        cuts = sorted({0, den, *thresholds.values()})
        for partial in product((None, 0, 1), repeat=len(ns)):
            eligible = [b for b in thresholds if all(x is None or x == y for x, y in zip(partial, b))]
            unknown = 0
            for a, b in zip(cuts, cuts[1:]):
                state = dict(zip(ns, partial))
                law.bounding_update(state, v, a)
                outcomes = {int(a < thresholds[z]) for z in eligible}
                assert state[v] == (next(iter(outcomes)) if len(outcomes) == 1 else None)
                unknown += (b-a)*int(state[v] is None)
                checks += 1
            assert F(unknown, den) <= sum(law.influences[v][w] for w, bit in zip(ns, partial) if bit is None)
    return checks


def raw_controls(rng):
    n, edges = 4, list(combinations(range(4), 2))
    matching = [(0, 2), (1, 3)]
    t = F(1, 8)
    counts = Counter()
    for signs in ((1,)*6, (-1,)*6, (1,-1,1,1,-1,1)):
        rows, fixed, pins = pinned_graph(n, edges, matching, signs)
        sites = {abs(x) for r in rows for x in r}
        law = CubicPortLaw(rows, fixed, pins, t)
        assert law.alpha < F(3, 4)
        for star in law.stars:
            weights = sorted(ternary_products(star.table))
            assert weights[-1]/weights[0] == F(65, 16) and weights[-1] > sum(weights[:-1])
        counts["map_intervals"] += check_random_maps(law)
        # Use literal NAE tests as the independent target. All ordinary
        # exteriors and the nine private bits of each star are supplied.
        free = sites-fixed.keys()-pins.keys()
        assert free == set(law.ports) | law.bonds.keys()
        relevant = [r for r in rows if free.intersection(map(abs, r))]
        base = sum(fails(r, fixed | pins) for r in rows if not free.intersection(map(abs, r)))
        masses = Counter()
        for bits in product(BITS, repeat=len(free)):
            word = fixed | pins | dict(zip(sorted(free), bits))
            mass = t**(base+sum(fails(r, word) for r in relevant))
            masses[tuple(word[v] for v in law.ports)] += mass
            counts["literal_atoms"] += 1
        for bits, total in masses.items():
            p = dict(zip(law.ports, bits))
            assert law.weight(p) == total
            for i, v in enumerate(law.ports):
                ns, den, thresholds = law.updates[v]
                prob = F(thresholds[tuple(p[w] for w in ns)], den)
                zero, one = bits[:i]+(0,)+bits[i+1:], bits[:i]+(1,)+bits[i+1:]
                assert prob == masses[one]/(masses[zero]+masses[one])
                counts["conditionals"] += 1
        # Try scrambled gauges, inconsistent body values, shared pins, and
        # free private exteriors; verify the resulting atom after reconstruction.
        for arbitrary in BITS:
            supplied = ({v: rng.randrange(2) for v in fixed} if arbitrary else fixed)
            exterior = ({v: b for j, (v,b) in enumerate(sorted(pins.items())) if j % 4}
                        | {min(law.bonds): 0} if arbitrary else pins)
            gauge = {v: rng.randrange(2) for v in sites}
            gauged = [tuple(-x if gauge[abs(x)] else x for x in row) for row in rows]
            rng.shuffle(gauged)
            mapped = CubicPortLaw(gauged, {v: b ^ gauge[v] for v,b in supplied.items()},
                                  {v: b ^ gauge[v] for v,b in exterior.items()}, t)
            assert mapped.alpha < F(3, 4)
            for _ in range(5):
                word = mapped.sample(rng)
                assert word.keys() == sites and (mapped.fixed | mapped.pins).items() <= word.items()
                expanded = mapped.weight(word)
                for x, (u, v, left, right) in mapped.bonds.items():
                    w = [left[word[u]].sums[(b,)]*right[word[v]].sums[(b,)] for b in BITS]
                    expanded *= w[word[x]]/sum(w)
                fillings = [f for s in mapped.stars for f in s.fillings[word[s.port]]]
                for f in [*fillings, *mapped.ordinary]:
                    key = tuple(word[v] for v in f.contacts)
                    local = tuple(word[v] for v in f.packet.outside)
                    expanded *= dict(f.options[key])[local]/f.sums[key]
                assert expanded == t**sum(fails(r, word) for r in gauged)
                counts["perfect_draws"] += 1
    return counts


if __name__ == "__main__":
    print("Series tables and sharp endpoint cases:", *series_checks(F(1, 8)))
    for key, value in sorted(raw_controls(Random(5931)).items()):
        print(key, value)
