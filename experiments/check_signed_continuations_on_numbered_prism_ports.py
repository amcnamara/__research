"""Independent signed-port prices by literal interior minima and disjoint named masks."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random
import sys

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_cut_observables_on_disjoint_sat_name_pairs import bits, received_bundles
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from cut_characters_of_disjoint_named_sat_measurements import PairedBundles, parity
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedExactOne, compile_exact_one_prism


def words(n, rows):
    return [w for w in range(1 << n) if all(
        sum((w >> (abs(i)-1) & 1) ^ (i < 0) for i in row) == 1 for row in rows)]


def pr(law, mask, flip=0):
    return F(sum(count for w, count in law.items() if ((w ^ flip) & mask).bit_count() % 2 == 0),
             sum(law.values()))


def three_ports(law, sign):
    # Raw spin moments of three ports, then probabilities of even parity.
    moment = [2*pr(law, i)-1 for i in range(8)]
    cov = [moment[i ^ j]-moment[i]*moment[j] for i, j in ((1,2), (2,4), (4,1))]
    assert cov[0]*cov[1]*cov[2] < 0
    survives, worst, squares = [], [], []
    for f in range(8):
        p = [pr(law, i, f) for i in range(8)]
        def gap(k):
            return max(p[i]*p[j]-p[i ^ j] for i in range(8) for j in range(8)
                       if max(i, j, i ^ j) <= k)
        if gap(6) == 0:
            survives.append(f)
        worst.append(gap(7))
        squares.append(max((p[i]*p[j])**2-p[i ^ j]**2 for i,j in product(range(8),repeat=2)))
    assert survives == [7 if sign else 3]
    assert min(worst) == (F(1,8) if sign else F(2,25))
    assert min(squares) == (F(5,64) if sign else F(44,625))
    # Exact ghost-relative moments in a positive model. For the hidden star
    # each terminal edge has tanh 1/sqrt(2), the ghost edge 1/sqrt(8).
    # For the four-vertex graph, condition on c relative to the ghost.
    if sign:
        fit = [F(1, 2**((k.bit_count()+3*(k.bit_count()%2))//2)) for k in range(8)]
    else:
        def conditional(k, c):
            return (c if k & 4 else 1)*(F(1,2) if c == 1 else 0)**((k & 3).bit_count())
        fit = [F(4,5)*conditional(k, 1)+F(1,5)*conditional(k, -1) for k in range(8)]
    assert fit[:7] == [pr(law, k, survives[0]) for k in range(7)]
    assert fit[7] != pr(law, 7, survives[0])
    print("signed covariances, centered fits, triple wanted/obtained, worst residual",
          cov, survives, pr(law,7,survives[0]), fit[7], min(worst), flush=True)


@cache
def minima(a,b):
    local = local_prices(0,a,b)
    least = min(local)
    picked = tuple(i for i,p in enumerate(local) if p == least)
    assert a != b and min(local) == -5 and len(picked) == 3
    return picked


def branch(ref, shore, system, readout):
    """A variable here is an entire 12-bit interior. Split only at disconnected checks."""
    n = len(ref.old)
    choices = {}
    graph = nx.Graph()
    for i,(a,b) in enumerate(ref.ends):
        graph.add_node(i)
        choices[i] = [v << (n+12*i) for v in minima(shore>>a & 1, shore>>b & 1)]
    eqs = {}
    for mask, rhs in system.checks:
        i,j = sorted((ix-n)//12 for ix in bits(mask))
        assert i >= 0 and i != j
        graph.add_edge(i,j)
        eqs.setdefault((i,j), []).append((mask,rhs))
    total, exemplar = Counter({0: 1}), {0: shore}
    for component in nx.connected_components(graph):
        order, satisfied = [], []
        while len(order) < len(component):
            v = max(component-set(order), key=lambda i: (len(set(graph[i]) & set(order)),len(graph[i]),-i))
            satisfied.append([row for j in graph[v] if j in order for row in eqs[tuple(sorted((v,j)))]])
            order.append(v)
        group, sample = Counter(), {}
        def visit(depth, current):
            if depth == len(order):
                # A raw tap equals this bundle's spin XOR shift. Apply shifts
                # exactly once after joining all independent interiors.
                w = sum(((current >> ix) & 1) << h for h, ix in enumerate(readout))
                group[w] += 1
                sample[w] = current
                return
            for value in choices[order[depth]]:
                if all(((current | value) & m).bit_count()%2 == b for m,b in satisfied[depth]):
                    visit(depth+1, current | value)
        visit(0,0)
        if not group:
            return Counter(), {}
        new, samples = Counter(), {}
        for x,a in total.items():
            for y,b in group.items():
                new[x ^ y] += a*b
                samples[x ^ y] = exemplar[x] | sample[y]
        total,exemplar = new,samples
    offset = sum(system.shifts[ix] << h for h,ix in enumerate(readout))
    return Counter({w^offset: c for w,c in total.items()}), {w^offset:v for w,v in exemplar.items()}


def layouts(side):
    if side == 6:
        for t, s in ((0,0),(0,1),(1,1)):
            rows = ((1,2,(-1)**t*5),(3,4,(-1)**(s ^ t)*5))
            for suffix in range(1+s):
                yield (s,t,suffix), 5, rows, ((3,5,-2),)
    else:
        for s, suffix in product(range(2), repeat=2):
            rows = ((1,4,5), (2,5,6), (3*(-1)**s,6,4))
            yield (s,0,suffix), 6, rows, ((2,2,3),)


def assembly(case, side, n, rows, later, suffix):
    def compile_job(extra, probe):
        return compile_exact_one_prism(GuardedExactOne(n, rows+extra, probe), side)
    job = compile_job(later if suffix else (), 1)
    layout = job.physical(case)[0][:-14]
    extra = []
    taps = []
    for probe in range(1, n+1):
        # Use the *last* available ports, even before attaching the continuation.
        future = compile_job(later, probe)
        observations, pair = future.physical(case)
        assert observations[:len(layout)] == layout
        extra.extend(observations[-14:])
        taps.append(tuple(pair))
    assert job.source_edges == 2*n and job.ground_factor == 2**n * 3**(job.spare+3)
    return job, layout + tuple(extra), tuple(taps)


def linked_queries(bundles, observations, taps, original, hist, examples, masks):
    for k in masks:
        pieces = [taps[i] for i in bits(k)]
        bridges = tuple(((a[1], b[0]),0) for a,b in zip(pieces, pieces[1:]))
        endpoints = (pieces[0][0],pieces[-1][1])
        test = PairedBundles(bundles, observations+bridges)
        assert test.checks == original.checks and test.dimension == original.dimension-len(bridges)
        zero = 0
        for y,x in examples.items():
            section = test.section(x)
            assert test.character(section,endpoints) == (k & y).bit_count()%2
            assert all(test.character(section,(a,)) is None for a in endpoints)
            zero += hist[y]*(1-test.character(section,endpoints))
        assert F(zero,sum(hist.values())) == pr(hist,k)


def signed_price(reader, case, pins, observed, combined):
    native = reader.native
    assert len(combined) == len(native.sites) and all(combined[v] == b for v,b in pins.items())
    named = sum((1 ^ int(native.mapping[v]<0) ^ combined[abs(native.mapping[v])]) << k
                for k,v in enumerate(native.sites))
    cost, w = native.complete(named)
    assert w.items() >= combined.items()
    assert all(parity(w[v] for v in ns) == b for ns,b in observed)
    assert literal_loss(case.native.printed,w,set(w)) == cost
    return cost,w


def change_field(reader, frame, ref, ix, examples, weight):
    # Flip precisely one name at each of p,c,d on one received private triangle.
    for v in ref.triangles[ref.nodes[ix]]:
        frame ^= ref.bundles[v] & -ref.bundles[v]
    bad = reader.condition(frame,weight)
    assert bad.field == 1 << ix and bad.gauge == ref.gauge
    assert bad.fixed_losses == ref.fixed_losses and bad.loss_shift == ref.loss_shift+2
    prices = {w: ref.spins.energy(x)-4*(x>>ix & 1) for w,x in examples.items()}
    assert set(prices.values()) == {ref.spins.floor-4,ref.spins.floor}
    chosen = Counter({w:1 for w,cost in prices.items() if cost == ref.spins.floor-4})
    assert len(chosen) == 2 and pr(chosen,1) in (F(1,2),F(1))
    return pr(chosen,1)


def fixture(side, decorated):
    prism = nx.circular_ladder_graph(side)
    rich,_ = triangle_rich_cubic(prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    return case, NumberedCyclicSAT(case.native.printed)


def received(side, decorated, data=None, *, score=True):
    case, reader = data or fixture(side,decorated)
    pins = physical_pins(case,case.frame(0,Random(64571)))
    frame = reader.read_pins(pins)
    repeats = 76*side+31
    weight = grid_weight(COLD_CELL)**repeats
    ref = reader.condition(frame,weight)
    assert ref.field == 0 and len(ref.nodes) == 38*side and ref.spins.floor == -16*side
    assert ref.spins.q * (1 << len(ref.nodes)) < F(1,2**(7*repeats-len(ref.nodes)))
    bundles = received_bundles(reader.native,ref)
    color = nx.bipartite.color(ref.old)
    shores = [sum((c^t) << v for v,c in color.items()) for t in (0,1)]
    expected, costs_expected = {
        (6,False): ("6092c91d",(1073864,1113311)),
        (6,True): ("02038d65",(1094771,1088927)),
        (8,False): ("6ee1d135",(1858953,1947135)),
        (8,True): ("6a18ba51",(1913834,1933643)),
    }[side,decorated]
    digest = stream_digest(case.native.printed)
    assert digest.startswith(expected)
    print("numbered",side,decorated,len(case.native.printed),digest,flush=True)
    before, results, fixed = {}, {}, None
    attached, returned = [], []
    for key,n,rows,later in layouts(side):
        s,t,suffix = key
        job,obs,taps = assembly(case,side,n,rows,later,suffix)
        system = PairedBundles(bundles,obs)
        if fixed is None:
            fixed = taps
        assert fixed == taps
        if not suffix:
            before[s,t] = obs
        else:
            # This is an addition on unused names, leaving all old signed targets intact.
            assert set(before[s,t]) < set(obs)
            attached.append(set(obs)-set(before[s,t]))
        readout = []
        for pair in taps:
            i,j = (system.owner[v] for v in pair)
            assert i == j and not set(pair).intersection(v for ids,_ in obs for v in ids)
            assert system.rows[i] == parity(system.term[v] for v in pair)
            readout.append(i)
        checks = len(obs) - 14*n
        assert checks == 30*len(system.checks)
        assert system.dimension == 29*len(ref.nodes) - len(obs) + len(system.checks)
        outcomes = [branch(ref,shore,system,readout) for shore in shores]
        turns = [sum(h.values()) for h,_ in outcomes]
        assert turns.count(0) == 1
        hist,examples = max(outcomes, key=lambda x:sum(x[0].values()))
        assert hist == Counter({w:job.ground_factor for w in words(n,rows+(later if suffix else ()))})
        assert all(ref.spins.energy(x) == ref.spins.floor for x in examples.values())
        results[key] = hist
        masks = range(1,8)
        linked_queries(bundles,obs,taps,system,hist,examples,masks)
        if side == 6 and not t and not suffix:
            three_ports(hist,s)
            if s:
                changed = change_field(reader,frame,ref,readout[4],examples,weight)
                assert pr(hist,1) == F(3,4)
                print("changed field, even marker before/after",pr(hist,1),changed,flush=True)
        y = min(hist)
        section = system.section(examples[y])
        sample = system.lift(section,Random(551+sum(key)))
        assert all((sample[a]^sample[b]) == (y>>i & 1) for i,(a,b) in enumerate(taps))
        costs = ()
        if score:
            costs,w = signed_price(reader,case,pins,obs,pins|sample)
            if suffix:
                returned.append(w)
        print("case, old shore counts, log2 lifts, marker=0, word, prices", key, turns,
              system.dimension, pr(hist,1), y, costs,flush=True)
    assert len(attached) == 2 and len(attached[0]) == 90 and attached[0] == attached[1]
    if score:
        p,variables,rows,raw = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,returned)
        assert raw == costs_expected and (side != 8 or 16*raw[0] < 45*p < 16*raw[1])
        print("registered continuation, pivots, names, literal clauses each, both costs",p,variables,rows,raw,flush=True)
    if side == 6:
        first,second = (results[1,t,0] for t in (0,1))
        assert all(pr(first,k) == pr(second,k) for k in range(17))
        assert [pr(results[1,t,1],1) for t in (0,1)] == [0,1]
        assert [sum(a!=b for a,b in zip(before[0,0],before[1,t])) for t in (0,1)] == [1,1]
    else:
        first,second = (results[s,0,0] for s in (0,1))
        assert all(pr(first,k) == pr(second,k) == F(1,2) for k in range(1,7))
        assert [pr(h,7) for h in (first,second)] == [0,1]
        assert [pr(results[s,0,1],1) for s in (0,1)] == [1,0]
        assert sum(a!=b for a,b in zip(before[0,0],before[1,0])) == 1


if __name__ == "__main__":
    for mode in sys.argv[1:] or ("6-0","6-1","8-0","8-1"):
        side, dec = map(int,mode.split("-"))
        assert side in (6,8) and dec in (0,1)
        received(side,bool(dec))
