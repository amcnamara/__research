"""Audit actual pulled-back star prices, rounded bank measures and a switched socket draw."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random
from unittest.mock import patch

import networkx as nx
import nonlocal_five_clause_exchanges_on_a_stub_expander as stub_writer

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import encode_frames, old_chain
from direct_native_costs_on_pooled_numbered_sat_stars import (
    native_piece_fit, numbered_native_pair, pair_graph, pivot_minimum, pool_stars,
)
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import connect_and_complement
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from nonlocal_five_clause_exchanges_on_a_stub_expander import ExchangedSource, exchange_inventory, stub_permutations
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_source
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def original_losses(clauses, bits):
    return sum(not any(bits[abs(lit)] != (lit < 0) for lit in c) for c in clauses)


def old_source(spacing, moved, seed):
    """Edit two signed rows per active core before asking for any folded masks."""
    active = tuple(spacing*i for i in range(8))
    raw = old_chain(8*spacing)
    changed = list(raw)
    rot, match = stub_permutations(1)
    changes = set()
    for i, core in enumerate(active):
        for j, (left, right) in enumerate(((match, rot), (rot, match)), 3):
            idx = 5*core+j
            new = list(map(abs, raw[idx]))
            dest = (i+2) % 8, left[i], right[i]
            for a in range(3-moved, 3):
                new[a] = 3*active[dest[a]]+a+1
            forbidden = (2*i + 3*j + 2) % 7
            changed[idx] = tuple(-v if forbidden >> a & 1 else v for a, v in enumerate(new))
            changes.add(idx)
    rng = Random(seed)
    swaps = {v for v in range(1, 24*spacing+1) if rng.getrandbits(1)}
    def rephase(rows):
        return tuple(tuple(-v if abs(v) in swaps else v for v in row) for row in rows)
    witness = {v: int(v not in swaps) for v in range(1, 24*spacing+1)}
    data = ExchangedSource(rephase(changed), rephase(raw), witness, active, (rot, match), frozenset(changes))
    assert all(len(set(map(abs, row))) == 3 for row in data.rows)
    assert set(Counter(abs(v) for row in data.rows for v in row).values()) == {5}
    assert original_losses(data.rows, data.witness) == 0
    assert all(sum(abs(x) != abs(y) for x,y in zip(data.original[k],data.rows[k],strict=True)) == moved
               for k in data.changed)
    return data


def anchor_cost(data):
    near = defaultdict(set)
    for row in data.original:
        names = tuple(map(abs, row))
        for v in names:
            near[v].update(names)
    centered = {}
    bad = 0
    for row in data.rows:
        names = tuple(sorted(map(abs,row)))
        centre = max(names, key=lambda x: (sum(v in near[x] for v in names),-x))
        assert centered.setdefault(names,centre) == centre
        bad += sum(v not in near[centre] for v in names)
    return F(bad, 3*len(data.rows))


def stars_of(rows):
    return [rows[i:i+30] for i in range(0, len(rows), 30)]


def direct_cost(rows, values):
    """Independently minimize each displayed raw pivot on each actual exterior."""
    pair = [0, 0]
    common = 0
    for star in stars_of(rows):
        table = [[0, 0], [0, 0]]
        for pivot, a, b in star:
            av, bv = values[abs(a)] ^ (a<0), values[abs(b)] ^ (b<0)
            if av == bv:
                table[av][pivot<0] += 1
        for orientation in range(2):
            pair[orientation] += min(table[orientation])
        common += min(table[0][j] + table[1][j] for j in range(2))
    return tuple(pair), common


def supported_rows(data, selected, seed):
    with patch.object(stub_writer,"encode_frames",side_effect=lambda symbolic, _: symbolic):
        symbolic = exchange_inventory(data,subset=selected,heavy=1,seed=seed)
    # Spell each mask as a function on the actual unsigned six-site domain. Masks 0
    # and 10 ignore the first-copy coordinate. Masks 2 and 4 use its first variable.
    frozen = data.rows[5*data.active[min(selected)]+2]
    frozen_axis = abs(frozen[0])
    def valid(row):
        names = tuple(map(abs,row))
        return [dict(zip(names,bits)) for bits in product((0,1),repeat=3)
                if any(b != (lit<0) for lit,b in zip(row,bits,strict=True))]
    second = valid(frozen)
    by_names = {}
    comparisons = 0
    for frame, _ in symbolic:
        records = {c for (c,_,_),_ in frame}
        usable_left = set.intersection(*(set(map(abs,data.rows[c])) for c in records))
        assert len({idx for (_,_,idx),_ in frame}) == 60 and usable_left
        left_options = {(v,f) for v in usable_left for f in range(1,15)}
        for j, (one,two) in enumerate(zip(frame[::2],frame[1::2],strict=True)):
            (c,a,_),sa = one
            (d,b,_),sb = two
            assert c == d
            row = data.rows[c]
            names = tuple(sorted(map(abs,row)))
            assert by_names.setdefault(names,c) == c
            allowed = list(product(valid(row),second))
            assert len(allowed) == 49
            differing = set()
            for first,other in allowed:
                frozen_bit = other[frozen_axis]
                point = frozen_bit + 2*first[abs(row[0])]
                difference = (a >> point & 1) ^ (b >> point & 1)
                differing.add(difference)
                if difference ^ (sa<0) ^ (sb<0) == 0:
                    left_options = {(v,f) for v,f in left_options
                                    if (f >> (frozen_bit+2*first[v]) & 1) != (j >= 15)}
                comparisons += 1
            assert differing == {0,1}
        assert left_options, "no common left table supports every literal in this star"
    inventory = encode_frames(symbolic,seed)
    assert inventory == exchange_inventory(data,subset=selected,heavy=1,seed=seed)
    return inventory, comparisons


def switched_scan():
    data = old_source(13, 3, 17041)
    # One supported chart for each of the three new, distant sites is included.
    selected = (0, 1, 2, 4)
    inventory, supported = supported_rows(data,selected,80107)
    frames = [f for f, count in inventory for _ in range(count)]
    copies = 32
    lift = SocketLift(frames,copies,64,Random(3751),by_sign=True)
    # Change the realized incidence graph while preserving each clone's two quotas.
    ports = next(ports for group, ports in sorted(lift.groups.items())
                 if len(lift.clouds[abs(group)]) >= 2)
    first = ports[0]
    second = next(port for port in ports if first[0] != port[0]
                  and lift.edge(first)[1] != lift.edge(port)[1])
    before = Counter(lift.edge(port)[1] for port in ports)
    first_clone, second_clone = lift.edge(first)[1], lift.edge(second)[1]
    lift.swap(first, second)
    assert (lift.edge(first)[1], lift.edge(second)[1]) == (second_clone, first_clone)
    assert before == Counter(lift.edge(port)[1] for port in ports)
    raw = ordinary_rows(tuple(lift.materialize()))
    rng = Random(755013)
    clones = {v for labels in lift.clouds.values() for v in labels}
    flips = {v for v in sorted(clones) if rng.getrandbits(1)}
    pivots = {abs(p) for p, _, _ in raw}
    pivot_flips = {p for p in sorted(pivots) if rng.getrandbits(1)}
    def signed(v, signs):
        return -v if abs(v) in signs else v
    raw = [(signed(p,pivot_flips),signed(a,flips),signed(b,flips)) for p,a,b in raw]
    candidates = dict(full_block_quotients(record_source(raw), [2,copies]))
    assert set(candidates) == {copies}
    coordinates = {v: candidates[copies].coordinates[v] for v in clones}
    canonical = {}
    for name, labels in lift.clouds.items():
        same = {(coordinates[v][0], coordinates[v][1] ^ (v in flips)) for v in labels}
        assert len(same) == 1
        canonical[name] = same.pop()
    assert len({t for t,_ in canonical.values()}) == len(canonical)
    factors = pool_stars(((s,1) for s in stars_of(raw)), coordinates)
    fit = native_piece_fit(factors, 3*(len(pivots).bit_length()-1))
    prices = []
    for i in range(13):
        word = fit.word if i == 0 else {t: rng.randrange(2) for t in fit.word}
        bits = {v: word[t]^flip for v, (t,flip) in coordinates.items()}
        pair, shared = direct_cost(raw,bits)
        assert pair[0] == pair[1] and sum(pair) <= shared == pivot_minimum(factors,word)
        prices.append((pair,shared))
    assert prices[0] == ((0,0),0) and any(c[1] > 0 for c in prices)
    results = []
    for decorated in (False,True):
        _, _, blocks = print_native(raw,decorated)
        printed = [tuple(row[::-1]) for block in blocks for row in block]
        del blocks
        rng.shuffle(printed)
        answer = numbered_native_pair(printed,use_pair_section=False)
        names = {abs(v) for row in printed for v in row}
        actual = tuple(original_losses(printed, w) for w in answer.words)
        assert all(bits.keys() == names for bits in answer.words)
        assert actual == answer.costs and max(actual)*32 < 3*len(raw)
        assert actual == (0,0) and answer.method == "native factor packing"
        assert answer.block_length == copies
        results.append((len(printed), len(names), answer.block_length, actual))
        del printed, answer
    return (len(data.rows),len(data.changed),anchor_cost(data),supported,(first,second),len(pivots),len(clones),len(flips),
            len(pivot_flips),list(candidates),len(fit.word),fit.largest_bundle,fit.cut,fit.before_refit,results)


def omission_attachments():
    frames = [tuple(range(60*i+1,60*i+61)) for i in range(3)]
    signed = connect_and_complement(frames,1,complete_connectors=True)
    raw = ordinary_rows(tuple(enumerate(signed)))
    sites = {abs(v) for frame in signed for v in frame}
    coords = {v:(v,0) for v in sites}
    factors = pool_stars(((s,1) for s in stars_of(raw)),coords)
    graph = pair_graph(factors)
    bundles = [nx.node_connected_component(graph,v) for v in (1,61,121)]
    assert [b & set(range(1,181)) for b in bundles] == [{1,2},{61,62},{121,122}]
    assert [len(b) for b in bundles] == [32,62,32]
    assert sum(map(len,bundles)) == len(set.union(*bundles))
    assert not any(graph.has_edge(a,b) for left,right in zip(bundles,bundles[1:])
                   for a in left for b in right)
    probes = 0
    for ends in product((0,1),repeat=3):
        bits = {v:(v-1)%2 ^ ends[(v-1)//60] for v in range(1,181)}
        for i,bundle in enumerate(bundles):
            bits.update(dict.fromkeys((v for v in bundle if v>180),ends[i]))
        assert bits.keys() == sites
        for star in signed[6:]:
            assert all((bits[abs(a)] ^ (a<0)) != (bits[abs(b)] ^ (b<0))
                       for a,b in zip(star[:30:2],star[1:30:2],strict=True))
            probes += 15
        assert pivot_minimum(factors,bits) == 0
        assert direct_cost(raw,bits) == ((0,0),0)
    return len(signed), len(factors), tuple(map(len,bundles)), probes


def tv_after_balancing():
    # Entries are counts at (pivot, arm, good/bad). Initial masses are balanced.
    ideal = (3,1)*4
    total = sum(ideal)
    bad = sum(ideal[1::2])
    cases = 0
    sharp = None
    for deleted in product(range(2),repeat=8):
        proper = [a-b for a,b in zip(ideal,deleted,strict=True)]
        lost = sum(deleted)
        for donor, recipient in product(range(8), repeat=2):
            if not proper[donor] or not proper[recipient]:
                continue
            new = proper.copy()
            new[donor] -= 1
            new[recipient] += 1
            shift = sum(max(a-b,0) for a,b in zip(new,proper,strict=True))
            retained = 0
            at_most = 0
            for v in (0,4):
                k = min(sum(new[v:v+2]),sum(new[v+2:v+4]))
                retained += 2*k
                at_most += min(k,new[v+1])+min(k,new[v+3])
            assert retained >= total - 2*lost - 2*shift
            assert at_most <= bad+shift
            if total > 2*lost+2*shift:
                assert F(at_most,retained) <= F(bad+shift,total-2*lost-2*shift)
            if deleted == (1,0,0,0,0,0,0,0) and (donor,recipient) == (4,3):
                sharp = F(at_most,retained)
                assert sharp == F(bad+shift,total-2*lost-2*shift) == F(5,12)
                assert max(abs(F(new[i],total-lost)-F(proper[i],total-lost)) for i in range(8)) == F(1,15)
            cases += 1
    assert sharp is not None
    return cases, sharp


def price(p, *, orientation, collision=F(1,2**25), tv=F(1,2**25), packing=F(1,2**25)):
    # Undo the normalization of the surviving proper law before charging moved mass.
    delta = (1-collision)*tv
    a = (p+delta)/(1-2*collision-2*delta)
    a = (1+packing)*a/(1+packing*a)
    d = a+F(1,8192)
    return (15 if orientation else 30)*2*d/(1+d)


def density_bounds():
    cases = ((F(3,20),True,F(2669,1000)), (F(309,2000),True,F(274,100)),
             (F(159,1000),True,F(281,100)), (F(1,14),False,F(2703,1000)),
             (F(181,2500),False,F(274,100)), (F(37,500),False,F(28,10)))
    scores = []
    for theta_u, separate, cap in cases:
        t = 2*theta_u/3
        upper = 1-(1-t/2)**2
        for u in (2,3,4,11,32,128):
            assert 1-(1-t/u)**u <= upper
        cost = price(upper, orientation=separate)
        assert cost < cap < F(45,16)
        scores.append((theta_u,separate,float(cost)))
    # An independent exact instance of packing distortion over mixed (not pure-bad) pivots.
    for a,b,c,d in product(range(1,4),repeat=4):
        f = F(a+c,a+b+c+d)
        for i,j in product((3,4,5),repeat=2):
            actual = F(i*a+j*c,i*(a+b)+j*(c+d))
            assert actual <= F(5,3)*f/(1+F(2,3)*f)
    return scores


if __name__ == "__main__":
    print("Supported signed bank perturbations, including the sharp retained fraction",tv_after_balancing())
    print("Upper native coefficients at the measured edit budgets",density_bounds())
    print("Full adjacent omission packets, pooled terms, bundle sizes and literal comparisons",omission_attachments())
    print("One-, two- and three-position costs on actual proper degree-five old scopes",
          [(n,anchor_cost(old_source(13,n,17041))) for n in (1,2,3)])
    print("Multi-position sockets and both complete scored words",switched_scan())
