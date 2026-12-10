"""Force aligned bank losses from actual named measurements on registered cubic SAT words."""

from random import Random

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from synthesizing_pauli_clause_updates import parity


def layers_of_received_pairs(ref, prices):
    graph = nx.Graph()
    for _,_,ends,_ in prices.tables:
        graph.add_edges_from((u,v) for (u,_),(v,_) in zip(*ends,strict=True))
    layers = sorted(map(sorted,nx.connected_components(graph)))
    if len(layers) != 30 or any(len(layer) != len(ref.bundles) for layer in layers):
        raise ValueError("the thirty lane classes are not consistently matched")
    layer_id = {v:i for i,layer in enumerate(layers) for v in layer}
    bank = None
    for _,_,ends,_ in prices.tables:
        current = frozenset(layer_id[v] for v,_ in ends[0][:15])
        rest = frozenset(layer_id[v] for v,_ in ends[0][15:])
        if current & rest or len(current) != 15 or len(rest) != 15:
            raise ValueError("a bank uses a repeated lane")
        if bank is None:
            bank = current,rest
        if {current,rest} != set(bank):
            raise ValueError("the same lane classes must define both banks")
    mixed = {layer_id[site] for site,signs in prices.literal_signs.items() if len(signs)>1}
    assert len(mixed) == 1
    selected = [sorted(side-mixed)[:3] for side in bank]
    return layer_id,selected


def scramble_equations(equations):
    """A unit-triangular row change followed by a row permutation preserves every measurement."""
    rows = []
    names = set()
    value = 0
    for support,bit in equations:
        names.symmetric_difference_update(support)
        value ^= bit
        rows.append((tuple(sorted(names)),value))
    Random(87234).shuffle(rows)
    return tuple(rows)


def physical_parity(native, signed_end, false_parity):
    names = []
    value = false_parity
    for site, sign in signed_end:
        address = native.mapping[native.sites[site]]
        names.append(abs(address))
        value ^= sign ^ 1 ^ int(address < 0)
    return tuple(names), value


def half_bank_controls(case, reader, ref, prices, pinned, repeats, layers, slots, sequence, contacts):
    """An odd false count in both mixed banks costs one on every mixed copy."""
    mixed = {groups[0]: ends for kind, groups, ends, _ in prices.tables if kind == 1}
    assert set(mixed) == set(ref.nodes)
    for _, partner in mixed.values():
        for site, sign in partner:
            pinned = (pinned & ~(1 << site)) | ((1-sign) << site)
    pins = physical_pins(case, pinned)
    assert reader.read_pins(pins) == pinned
    words = []
    for rank in (1, len(mixed)):
        measurements = []
        chosen = sorted(mixed)[:rank]
        for group in chosen:
            free, _ = mixed[group]
            measurements.append(physical_parity(reader.native, free[:15], 1))
            measurements.append(physical_parity(reader.native, free, 0))
        solver = MeasuredNativeRepair(reader, pins, measurements)
        assert solver.rank == len(solver.fiber.logical) == rank
        result = solver.repair()
        assert len(result.flipped) == rank and result.odd == rank
        for group in chosen:
            end = mixed[group][0]
            counts = [sum(((result.word >> site) & 1) != sign for site, sign in bank)
                      for bank in (end[:15],end[15:])]
            assert counts == [1,1]
        assert solver.prices.prices(result.word).actual == (0,2*rank,0)
        assert result.certificate == (0,2*rank,0)
        cost, word = reader.native.complete(result.word)
        assert cost == 2*rank == literal_loss(case.native.printed, word, set(word))
        assert all(word[v] == bit for v, bit in pins.items())
        assert all(sum(word[v] for v in names)%2 == bit for names,bit in measurements)
        words.append(word)
    _,_,rows,costs = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert costs == (2*repeats,2*repeats*len(mixed))
    print("registered half-bank ranks, exact native excess, raw clauses",
          (1,len(mixed)),costs,rows,flush=True)

    # Adding matched wrong lanes leaves the remaining two bank parities independent
    # of them after the full bundle parity has been fixed.
    n = len(mixed)
    pivots = (7*repeats+6)*n//2
    words = []
    expected = []
    exact = lambda t: repeats*(9*n+2*t+contacts(t))
    crossing = next(t for t in range(n+1) if 16*exact(t) >= 45*pivots)
    for t in (crossing-1,crossing):
        thick = set(sequence[:t])
        observations = []
        for group, (end,_) in sorted(mixed.items()):
            p = 2 + int(group in thick)
            fixed_layers = set(slots[0][:p]+slots[1][:p])
            for v, sign in end:
                if layers[v] in fixed_layers:
                    observations.append(physical_parity(reader.native, [(v,sign)], 1))
            observations.append(physical_parity(reader.native,end[:15], (p+1)%2))
            observations.append(physical_parity(reader.native,end,0))
        solver = MeasuredNativeRepair(reader,pins,scramble_equations(observations))
        assert solver.rank == 5*n+2*t and len(solver.fiber.logical) == n
        result = solver.repair()
        rank = solver.rank
        cut = 3*t-2*contacts(t)
        assert 4*exact(t) == repeats*(7*rank+n-2*cut)
        cost, word = reader.native.complete(result.word)
        assert all(sum(word[v] for v in names)%2 == b for names,b in observations)
        assert all(word[v] == bit for v,bit in pins.items())
        assert cost == exact(t)//repeats == literal_loss(case.native.printed,word,set(word))
        words.append(word)
        expected.append(exact(t))
        print("matched lanes plus odd remaining banks, rank, thick, cut, exact native loss",
              rank,t,cut,exact(t),flush=True)
    _,_,rows,costs = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert costs == tuple(expected) and 16*costs[0] < 45*pivots <= 16*costs[1]
    print("sharp-density pair, raw clauses, original scores",rows,costs,flush=True)


def case_test(decorated):
    graph = nx.MultiGraph([(0,1)]*3)
    rich,_=triangle_rich_cubic(graph)
    case = independent_set_print(rich,decorated,repeats=1,seed=92113+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    ref = reader.condition(0)
    prices = ObservedFramePrices.received(reader)
    layer_id,slots = layers_of_received_pairs(ref,prices)
    limited = set(slots[0]+slots[1])
    partners = {p for p,_,_ in ref.triangles.values()}
    pinned = 0
    for g in ref.absolute:
        for v in indices(ref.bundles[g]):
            signs = prices.literal_signs[v]
            value = next(iter(signs)) if len(signs)==1 else 0
            if g in partners and layer_id[v] in limited:
                assert len(signs)==1
                value ^= 1
            pinned |= value << v
    pins=physical_pins(case,pinned)
    assert reader.read_pins(pins)==pinned
    R=2*len(rich)+31
    N=len(rich)
    P=(7*R+6)*N//2
    free_graph = nx.Graph()
    for kind,groups,_,_ in prices.tables:
        if kind==0:
            free_graph.add_edge(*groups)
    assert set(free_graph) == set(ref.nodes) and set(dict(free_graph.degree()).values())=={3}
    sequence = []
    high = set()
    while len(high)<N:
        v = min(set(free_graph)-high, key=lambda v:(-len(set(free_graph[v])&high),v))
        high.add(v)
        sequence.append(v)
    contacts = lambda t: free_graph.subgraph(sequence[:t]).number_of_edges()
    exact = lambda t: R*(7*N+2*t+contacts(t))
    crossing = next(t for t in range(N+1) if 16*exact(t)>=45*P)
    words, predicted = [], []
    for t in (crossing-1,crossing):
        high = set(sequence[:t])
        obs = []
        for g in ref.nodes:
            chosen = set(slots[0][:2]+slots[1][:2]) if g not in high else limited
            for v in indices(ref.bundles[g]):
                if layer_id[v] in chosen:
                    (sign,) = prices.literal_signs[v]
                    physical = reader.native.mapping[reader.native.sites[v]]
                    value = (1-sign) ^ 1 ^ int(physical<0)
                    obs.append(((abs(physical),),value))
        solver=MeasuredNativeRepair(reader,pins,scramble_equations(obs))
        assert solver.rank==len(obs)==4*N+2*t and not solver.fiber.logical
        assert solver.complementary_inventory()
        # Both fitted parity vectors have the same provable exact original minimum.
        parity_source=pinned | (Random(75011+t).getrandbits(ref.sites)&~ref.pinned)
        result=solver.repair(parity_source)
        native_cost,word=reader.native.complete(result.word)
        assert all(word[v]==value for (v,),value in obs)
        assert all(word[v]==value for v,value in pins.items())
        assert all(not parity((parity_source^result.word)&ref.bundles[g]) for g in ref.nodes)
        assert native_cost==exact(t)//R==literal_loss(case.native.printed,word,set(word))
        words.append(word)
        predicted.append(exact(t))
        print("layout, N, thick vertices, fixed lane rank, cut edges, exact registered loss",
              decorated,N,t,solver.rank,3*t-2*contacts(t),exact(t),flush=True)
    p,_,rows,costs=checked_repeated_words(reader.native,reader.fibers.pinned,R,words)
    assert p==P and tuple(predicted)==costs and 16*costs[0]<45*P<=16*costs[1]
    print("registered exact cutoff crossing, P, raw clauses, optimum pair",p,rows,costs,flush=True)
    half_bank_controls(case,reader,ref,prices,pinned,R,layer_id,slots,sequence,contacts)


def growing_cut():
    for bricks in (112,224):
        graph = joined_diamonds(bricks)
        rich,_ = triangle_rich_cubic(graph)
        n = len(rich)
        assert n == 76*bricks
        owner = [v//4 for v in range(len(graph))]
        for u,v in graph.edges():
            if u//4 == v//4:
                cell = u//4
            else:
                cell = u//4 if u%4 == 1 else v//4
            owner.extend([cell]*12)
        repeats = 2*n+31
        pivots = (7*repeats+6)*n//2
        results = []
        for m in (27*bricks//112,27*bricks//112+1):
            thick = {v for v in rich if owner[v] < m}
            t = len(thick)
            assert t == 76*m and nx.cut_size(rich,thick) == 2
            rank = 5*n+2*t
            loss = repeats*(9*n+2*t+rich.subgraph(thick).number_of_edges())
            assert 4*loss == repeats*(7*rank+n-4)
            results.append((rank,loss))
        assert 56*results[0][0] == 307*n
        assert 16*results[0][1] < 45*pivots <= 16*results[1][1]
        print("actual substituted ring sites, rank/optimum on two adjacent cuts",n,results)


if __name__ == "__main__":
    for layout in (False,True):
        case_test(layout)
    growing_cut()
