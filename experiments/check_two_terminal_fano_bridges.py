"""Literal bridge contractions, two-copy orbits and the auxiliary port heat bath."""

from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_cubic_fano_port_marginal import pinned_graph
from check_thermal_fano_released_ports import native_star
from counting_cubic_fano_port_words import PortDeletion
from gram_on_a_linear_nae_core import copy
from sampling_two_terminal_fano_bridges import (
    BITS, PAIRS, BinaryPorts, BridgeMap, BridgeNetwork, FewNonwindingStars, small_cross,
)
from shared_fano_nae_exteriors import fails, wire_packets


def mixed_graph(shape, signed, pin_shared, rng, balanced=False):
    base = list(combinations(range(4), 2))
    count = 4
    links = []
    for u, v in base:
        h = count
        if shape == "diamond":
            count += 4
            links.extend([(u, h), (v, h+1)])
            links.extend((h+i, h+j) for i, j in base if (i, j) != (0, 1))
        else:
            count += 6
            links.extend([(u, h), (v, h), (h, h+1), (h+1, h+2), (h+1, h+3)])
            links.extend((h+2+i, h+2+j) for i, j in base if (i, j) != (0, 1))
    slots = [iter((4, 5, 6) if i < 4 else (4, 4, 5)) for i in range(count)]
    rows = wire_packets(count, [((i, next(slots[i])), (j, next(slots[j])),
                                 rng.choice((-1, 1)) if signed else 1) for i, j in links])
    ports = [137*i+copy(1, 0) for i in range(count)]
    groups, touches, degree, body = native_star(rows, set(ports))
    fixed = dict.fromkeys(body-set(ports), 0)
    pins = {v: rng.randrange(2) for v in degree if degree[v] == 1}
    for i, p in enumerate(ports):
        fixed[137*i+copy(4, 0)] = 1
        if i >= 4:
            for j in (copy(1, 2), copy(1, 3), copy(3, 0)):
                fixed[137*i+j] = 1
            if balanced:
                for packet in groups[p]:
                    private = [v for v in packet.outside if degree[v] == 1]
                    for x in private:
                        pins.pop(x, None)
                    values = (0, 0, 1, 1) if len(private) == 4 else (0, 1)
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
    if pin_shared:
        for j, x in enumerate(v for v in sorted(degree) if degree[v] == 2):
            if j % 7 == 0:
                pins[x] = rng.randrange(2)
        # Leave some true private bits free, including in the ordinary packets.
        for j, x in enumerate(sorted(pins)):
            if j % 31 == 0 and degree[x] == 1:
                del pins[x]
    if signed:
        gauge = {v for v in body | degree.keys() if rng.randrange(2)}
        rows = [tuple(-x if abs(x) in gauge else x for x in r) for r in rows]
        rng.shuffle(rows)
        fixed = {v: b ^ (v in gauge) for v, b in fixed.items()}
        pins = {v: b ^ (v in gauge) for v, b in pins.items()}
    return rows, BridgeNetwork(rows, fixed, pins, F(1, 64), ports[:4])


def raw_edge(rows, network, edge, bridge):
    stars = {s.port for s in bridge.stars}
    packets = [p for s in bridge.stars for p in s.group]+[end[0].packet for end in bridge.endpoints]
    outer_pairs = {frozenset(x) for p in packets for x in combinations(p.outside, 2)}
    selected = []
    for r in rows:
        ids = list(map(abs, r))
        if stars.intersection(ids) or any(frozenset(x) in outer_pairs for x in combinations(ids, 2)):
            selected.append(r)
    assert len(selected) == 26*len(stars)+12
    free = sorted(stars | {x for p in packets for x in p.outside if x not in network.pins})
    laws = {}
    # Evaluate the literal rows on integer words independently of the packet-profile formula.
    for b in PAIRS:
        fixed = network.fixed | network.pins | dict(zip(edge, b))
        specs = []
        for row in selected:
            masks = []
            for value in BITS:
                if any((fixed[abs(lit)] ^ (lit < 0)) != value for lit in row if abs(lit) in fixed):
                    continue
                masks.append((sum(1 << free.index(abs(lit)) for lit in row if abs(lit) not in fixed),
                              sum(1 << free.index(abs(lit)) for lit in row if abs(lit) not in fixed
                                  and value ^ (lit < 0))))
            specs.extend(masks)
        counts = Counter(sum((word & mask) == pattern for mask, pattern in specs)
                         for word in range(1 << len(free)))
        laws[b] = sum(mult*network.t**loss for loss, mult in counts.items())
    assert laws == bridge.evidence()
    return 4 << len(free)


def raw_atom(rows, network, table, ports, word):
    value = network.constant*ports.weight(word)
    for (v, w), bridge in network.bridges.items():
        b = word[v], word[w]
        model = bridge.models[b]
        value *= prod(f[tuple(word[x] for x in scope)] for scope, f in model.tables)/table[v, w][b]
        for star in bridge.stars:
            weights = star.port_weights(star.keys(word))
            value *= weights[word[star.port]]/sum(weights)
        fillings = [p for s in bridge.stars for p in s.fillings[word[s.port]]]
        fillings += [pair[i] for i, pair in zip(b, bridge.endpoints)]
        for f in fillings:
            key = tuple(word[x] for x in f.contacts)
            value *= dict(f.options[key])[tuple(word[x] for x in f.packet.outside)]/f.sums[key]
    for f in network.ordinary:
        value *= dict(f.options[()])[tuple(word[x] for x in f.packet.outside)]/f.sums[()]
    assert word.keys() == {abs(x) for r in rows for x in r}
    assert (network.fixed | network.pins).items() <= word.items()
    assert value == network.t**sum(fails(r, word) for r in rows)


def orbit_checks():
    t = F(1, 64)
    vectors = [(a, b) for a in (t*t, t, F(1, 7), F(1)) for b in range(4)]
    double = single = 0
    for (a, i), (b, j), perm in product(vectors, vectors, permutations(range(4))):
        x = [a if k == i else 1 for k in range(4)]
        y = [b if k == j else 1 for k in perm]
        direct = sum(u*v for u, v in zip(x, y))
        swapped = sum(u*v for u, v in zip(x, reversed(y)))
        assert min(direct, swapped)*(3+a*b) >= max(direct, swapped)*(2+a+b)
        double += 1
    for a, b in product((t, (1+t*t)/2, (1+t)/2, 1), repeat=2):
        assert (a+b)/(1+a*b) >= 2*t/(1+t*t)
        single += 1
    r = F(7, 9)
    assert 2*r**3 == F(686, 729)
    assert ((1-r**3)/(1+r**3))**2*F(99, 101)**2 > F(3, 25)
    # Absolute balanced-midpoint matrix, up to the common pinned packet scale.
    m = ((t, 1), (t, t))
    midpoint = ((1+t, 2), (2, 1+t))
    kernel = {(i, j): sum(m[i][x]*midpoint[x][y]*m[j][y] for x, y in PAIRS) for i, j in PAIRS}
    assert small_cross(kernel) == F(565378, 815425)
    assert all(kernel[b]*262144 == v for b, v in zip(PAIRS, (282689, 12545, 12545, 386)))
    odds = [64*F(12545, 282689)**(3-i)*F(386, 12545)**i for i in range(3)]
    cross = small_cross(kernel)
    assert cross < F(25, 36)
    for x, y in product(odds, repeat=2):
        assert x*y/(36*(1+x+y+cross*x*y)**2) > F(1, 5100000)
    return single, double


def auxiliary_checks():
    # One exact two-port bridge with an explicitly enumerated reference interior.
    z = [F(1, 3), F(2, 3)]
    ratios = [{(0, 0): F(1), (0, 1): F(3, 4), (1, 0): F(2), (1, 1): F(3, 2)},
              {(0, 0): F(1), (0, 1): F(5, 4), (1, 0): F(1, 2), (1, 1): F(5, 8)}]
    fields = {0: [F(1), F(3, 2)], 1: [F(1), F(4, 3)]}
    unary = {b: fields[0][b[0]]*fields[1][b[1]] for b in PAIRS}
    means = {b: sum(z[j]*ratios[j][b] for j in BITS) for b in PAIRS}
    target = {b: unary[b]*means[b] for b in PAIRS}
    p = {b: mass/sum(target.values()) for b, mass in target.items()}
    conduct = Counter()
    maps = 0
    for i, j in PAIRS:
        weights = {b: unary[b]*(ratios[i][b]+ratios[j][b])/2 for b in PAIRS}
        for a, b in product(PAIRS, repeat=2):
            pool = z[i]*z[j]*ratios[j][a]/means[a]
            conduct[a, b] += p[a]*pool*weights[b]/sum(weights.values())
    for b in PAIRS:
        assert sum(conduct[a, b] for a in PAIRS) == p[b]
    assert all(conduct[a, b] == conduct[b, a] for a, b in product(PAIRS, repeat=2))
    rng = Random(20846)
    for i, alt in product(BITS, product(BITS, repeat=4)):
        last = {a: ratios[j] for a, j in zip(PAIRS, alt)}
        kernel = BridgeMap(fields, F(1, 64), {(0, 1): ratios[i]}, {(0, 1): last}, 2)
        baseline = {b: kernel.baseline.weight(dict(enumerate(b))) for b in PAIRS}
        for a in PAIRS:
            old = dict(enumerate(a))
            accepted = {b: baseline[b]*kernel.probability(old, dict(enumerate(b))) for b in PAIRS}
            target = {b: unary[b]*(ratios[i][b]+last[a][b])/2 for b in PAIRS}
            assert all(accepted[b]*sum(target.values()) == target[b]*sum(accepted.values()) for b in PAIRS)
            assert all(kernel.flag <= kernel.probability(old, dict(enumerate(b))) <= 1 for b in PAIRS)
            assert kernel.replay(old, rng).keys() == fields.keys()
            maps += 1
    bad = {(0, 0): F(100), (1, 1): F(100), (0, 1): F(1), (1, 0): F(1)}
    assert BinaryPorts(fields, {(0, 1): bad}, F(1, 64)).exact_proposal()(rng).keys() == fields.keys()
    return len(conduct), maps


def native_checks():
    rng = Random(698193)
    rows_count = entries = atoms = raw_words = prefixes = 0
    for shape, signed, pins in (("diamond", False, False), ("diamond", True, True), ("lobe", False, False)):
        rows, network = mixed_graph(shape, signed, pins, rng, balanced=(shape == "lobe"))
        rows_count += len(rows)
        ports = network.enumerated_ports()
        reference = PortDeletion(ports, measured_bonds=True)
        assert reference.rate < 1
        assert min(map(small_cross, ports.tables.values())) >= ((1-F(7, 9)**3)/(1+F(7, 9)**3))**2
        if shape == "lobe":
            assert all(small_cross(tab) == F(565378, 815425) for tab in ports.tables.values())
        entries += 4*len(ports.tables)
        if shape == "diamond" and not pins:
            edge, bridge = next(iter(network.bridges.items()))
            raw_words += raw_edge(rows, network, edge, bridge)
        target = {b: ports.weight(dict(zip(ports.ports, b))) for b in product(BITS, repeat=4)}
        total = sum(target.values())
        assert abs(network.deterministic_partition(F(1, 16))/(total*network.constant)-1) <= F(1, 16)
        assert abs(network.relative_partition(F(1, 16), F(1, 32), rng)/(total*network.constant)-1) <= F(1, 16)
        for length in range(4):
            for pre in product(BITS, repeat=length):
                fields = dict(reference.initial)
                for v, b in zip(ports.ports, pre):
                    reference.pin(v, b, fields)
                odds = [sum(w for z, w in target.items() if z[:length+1] == pre+(b,)) for b in BITS]
                assert reference.conditional_odds(ports.ports[length], fields, 4) == odds[1]/odds[0]
                prefixes += 1
        # The conditioned winding arrays exercise the true bridge samplers and their local ratios.
        small = network.new_map(2, rng)
        old = dict.fromkeys(ports.ports, 0)
        assert all(small.flag <= small.probability(old, dict(zip(ports.ports, z))) <= 1 for z in target)
        for _ in range(2):
            word = network.sample(rng)
            raw_atom(rows, network, ports.tables, ports, word)
            atoms += 1
    return rows_count, entries, raw_words, prefixes, atoms


def repair_checks():
    edges = list(combinations(range(4), 2))
    rows, fixed, pins = pinned_graph(4, edges, [(0, 1), (2, 3)], [-1]*6)
    t = F(1, 8)
    repair = FewNonwindingStars(rows, fixed, pins, t)
    assert 1 <= len(repair.sites) <= 4
    sites = {abs(x) for r in rows for x in r}
    free = sorted(sites-fixed.keys()-pins.keys()-set(repair.sites))
    base = fixed | pins | dict.fromkeys(repair.sites, 0)
    rows_here = [r for r in rows if not set(map(abs, r)) <= (fixed | pins).keys()]
    visited = set()
    for z in product(BITS, repeat=len(free)):
        zero = base | dict(zip(free, z))
        wzero = t**sum(fails(r, zero) for r in rows_here)
        for b in product(BITS, repeat=len(repair.sites)):
            word, accept = repair.transform(zero, b)
            target = t**sum(fails(r, word) for r in rows_here)
            assert target*t**(6*len(b)) == wzero*accept
            assert t**(12*len(b)) <= accept <= 1
            key = tuple(word[v] for v in sorted(set(free) | set(repair.sites)))
            assert key not in visited
            visited.add(key)
    class First(Random):
        def randrange(self, *args):
            return 0
    assert repair.sample(First(2913)).keys() == sites
    return len(visited), len(repair.sites)


def port_product_cost(n):
    """Directed enclosures on the cycle-plus-antipodes base with true one-port marginals."""
    k, field = ((282689, 12545), (12545, 386)), (1, 64)

    def diagonals(rounding, probabilities=None):
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.rounding = 50, 999999999, rounding
            mat = [[Decimal(k[a][c]*k[b][d]*k[c][d]*field[c]*field[d])
                    for c, d in PAIRS] for a, b in PAIRS]
            if probabilities:
                mat = [[x*x/probabilities[c]/probabilities[d] for x, (c, d) in zip(row, PAIRS)] for row in mat]
            def multiply(left, right):
                return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)] for row in left]
            state = [[int(i == j) for j in range(4)] for i in range(4)]
            half = n//2
            while half:
                if half % 2:
                    state = multiply(state, mat)
                half //= 2
                if half:
                    mat = multiply(mat, mat)
            diag = [state[i][PAIRS.index((b, a))] for i, (a, b) in enumerate(PAIRS)]
            return sum(diag), [sum(w for w, (a, _) in zip(diag, PAIRS) if a == j) for j in BITS]

    low, high = diagonals(ROUND_FLOOR), diagonals(ROUND_CEILING)
    bounds = []
    for rounding, own, other in ((ROUND_FLOOR, low, high), (ROUND_CEILING, high, low)):
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.rounding = 50, 999999999, rounding
            bounds.append([mass/other[0] for mass in own[1]])
    costs = []
    for rounding, denominator, probabilities in ((ROUND_FLOOR, high[0], bounds[1]),
                                                (ROUND_CEILING, low[0], bounds[0])):
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.rounding = 50, 999999999, rounding
            costs.append(diagonals(rounding, probabilities)[0]/denominator/denominator)
    return costs


if __name__ == "__main__":
    print("Single- and double-crossing orbit comparisons", orbit_checks(), flush=True)
    print("Reversible pool flows and common-map comparisons", auxiliary_checks(), flush=True)
    print("Native fair-pin repairs and selected shared pins", repair_checks(), flush=True)
    for n, lower, upper in ((128, "1.00055123", "1.00055124"), (1048576, "91.32697", "91.32699")):
        lo, hi = port_product_cost(n)
        assert Decimal(lower) < lo <= hi < Decimal(upper)
        print("Dispersed port product cost on", n, "vertices in", (lower, upper), flush=True)
    print("Printed rows, edge entries, literal hidden words, prefix odds and full native draws",
          native_checks(), flush=True)
