"""Check the packed-site geometry on literal rows and the asymptotic field and capacity certificates."""

from fractions import Fraction as F
from itertools import product
from types import SimpleNamespace

from crossed_control_rows_on_the_xor_path import GAIN, PrintedXorRing
from fields_at_a_given_spacer_order import color_series, normalize_log
from sampling_bounded_opposition_cycles import matching_cycles
from separating_long_physical_cycles import (BufferedUnaryOrder, ZonePacking, inventory_certificate, marked_rails,
                                            packed_matchings)
from truncating_physical_cycle_scores import connected_supports
from xor_output_parity_path import from_parity_clauses


def printed_geometry():
    n = 16
    ring = PrintedXorRing(n, 2, 1)
    base = BufferedUnaryOrder(ring)
    def decode(layout):
        return from_parity_clauses(layout.rows(), 1, layout.permutation.demand, {}, {1: 1}).stage
    stage = decode(base)
    universal = ZonePacking(stage, 1)
    chosen = universal.choose(8, 1)
    cycles, first, last = packed_matchings(n, chosen, 2, 2)
    assert tuple(map(len, cycles)) == (4, 4, 8)
    color = {v: i for i, c in enumerate(cycles) for v in c}
    _, _, bits = matching_cycles(n, first, last)
    assert sorted(2*m.bit_count() for m in bits) == [4, 4, 8]
    def keys(st, layout):
        for i in range(len(st.zones)):
            if i < n:
                yield ('edge', i)
                continue
            g, = st.members[i]
            group = st.base.groups[g]
            if group.kind == 'reward':
                yield ('reward', group.sites)
            else:
                pos, = st.base.positions[g]
                yield ('row', layout.original(pos[0]))
        for p in range(st.count):
            yield ('parent', p)
    by_key = dict(zip(keys(stage, base), universal.cliques, strict=True))
    assert len(by_key) == len(universal.cliques)
    count = cliques = singleton = moved = 0
    for hidden in product((0, 1), repeat=2):
        marked = marked_rails(cycles, hidden)
        layout = BufferedUnaryOrder(ring, marked)
        current = decode(layout)
        actual = ZonePacking(current)
        for pos, row in enumerate(layout.rows()):
            original = layout.original(pos)
            delta = abs(base.position(original)-pos)
            assert layout.position(original) == pos and delta <= 1
            assert row == ring.row(original)
            moved += delta
            count += 1
        for key, c in zip(keys(current, layout), actual.cliques, strict=True):
            assert c <= by_key[key]
            cliques += 1
        for v in range(ring.selectors+ring.total):
            touched = {color[e] for e in actual.reads[v]}
            assert len(touched-{2}) <= 1 and len(touched) <= 2
            singleton += 1
        for i, site in enumerate(chosen):
            assert all(universal.zones[site].isdisjoint(universal.zones[k]) for k in chosen[:i])
    return (count, moved, cliques, singleton), chosen


def larger_radius():
    totals = 0
    n = 84
    # Each foreground work zone holds a distinct spacer; parent and ordinary cliques convey the path adjacency.
    zones = [frozenset({1+i}) for i in range(n)]
    zones += [frozenset({1+i, 1+(i+1)%n}) for i in range(n)]
    parent = [frozenset({0, 1})]
    st = SimpleNamespace(base=SimpleNamespace(n=1, letters=range(n)), zones=zones,
                         parent_zones=parent, edge_groups=range(n))
    u = ZonePacking(st, 1)
    ports = tuple(frozenset(u.ball({v}, 1)-{v}) for v in range(n+1))
    for depth in (1, 2, 3, 4):
        chosen = set(u.choose(4, depth))
        checked = 0
        for c in connected_supports(ports, frozenset(range(n+1)), depth):
            assert len(chosen & set().union(*(u.reads[v] for v in c))) <= 1
            checked += 1
        totals += checked
    return totals


def strength_controls():
    results = []
    for power in (3000, 9000, 21000):
        k = 1 << power
        q = b = 1 << (power//3)
        c = inventory_certificate(k, 200000, 190)
        # 2bq successfully packed sites leave enough choices at every greedy step and an even background.
        assert 2*q*b*c['forbidden'] < k-2 and c['small_error']
        exponent = b*c['field']
        if power >= 9000:
            assert exponent > 2*power and c['selectors'] > 2*power
            # b GAIN theta/4 exceeds the canonical tie error with room for the stated field.
            assert exponent > 32
        results.append((power, c['depth'], c['forbidden'].bit_length(), exponent.numerator.bit_length()
                        -exponent.denominator.bit_length()))
    return results


def fields_and_menus():
    cases = 0
    for controls in product((0, 1), repeat=5):
        for marked in product((0, 1), repeat=5):
            first = tuple(y for v in controls for y in (v, 1, v, 1))
            second = tuple(y for v, m in zip(controls, marked) for y in ((v, v, 1, 1) if m else (v, 1, v, 1)))
            a, b = (normalize_log(color_series(w, 1))[1] for w in (first, second))
            assert b-a == GAIN*sum(on*(1-c) for c, on in zip(controls, marked))
            cases += 1
    q, backgrounds = 7, 2
    distributions = [[1+(s+1)*(f+3) % (11+s) for f in range(backgrounds << q)] for s in range(5)]
    menus = [[F(sum(t[f] for f in range(len(t)) if f % (1 << q) == h), sum(t))
              for t in distributions] for h in range(1 << q)]
    assert sum(map(sum, menus)) == len(distributions)
    assert min(map(max, menus)) <= F(len(distributions), 1 << q)
    return cases, len(menus), len(distributions)


if __name__ == "__main__":
    print("native unary row orders and disjoint all-match events", fields_and_menus(), flush=True)
    print("connected supports checked through four sites on the dilated host", larger_radius(), flush=True)
    print("log2 K, retained depth, forbidden-volume bits and field exponent bits", strength_controls(), flush=True)
    print("printed rows, one-step moves, cliques, singleton scopes and packed sites", printed_geometry(), flush=True)
