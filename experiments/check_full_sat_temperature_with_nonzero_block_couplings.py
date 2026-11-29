"""Check thermal row predictions, coupled edge updates, named masks and native words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_bulk_temperature_on_frustrated_nonplanar_stars import decorate, truncated_torus
from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from contracting_private_sat_blocks_with_weak_terminal_couplings import (
    PairUpdate, SignedBlockCurve, fill_named_high_bits, log2_interval,
)
from full_temperature_marginals_on_signed_diamonds import Diamond, DiamondBulkLaw, LOCAL_BITS, edge_key
from included_rows_at_one_common_sat_temperature import GRID_SIZE, grid_weight
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs


def records_for(groups, far, large, twisted=()):
    records = []
    for i,edges in enumerate(groups):
        r = 47+int(i < (3*len(groups)+4)//5) if large else 4
        c,s,b = (40,2,6) if large else (8,1,2)
        for j,(edge,count) in enumerate(zip(edges,(c,c,r,s,b,b,b-s),strict=True)):
            wrong = count if j == 5 else (c-2)//2 if far and j < 2 else 0
            records.extend((edge,int(k < wrong) ^ int(edge in twisted)) for k in range(count))
    return records


def local_tables():
    blocks = {}
    for r,far in product((4,47,48),range(2)):
        c,s,b = (8,1,2) if r == 4 else (40,2,6)
        signs = (c,c,r,s,b,-b,b-s)
        counts = {j:(max(v,0),max(-v,0)) for j,v in enumerate(signs)}
        if far:
            counts[0] = counts[1] = ((c+2)//2,(c-2)//2)
        blocks[r,far] = Diamond(range(6),tuple(range(7)),counts)
    positive = 0
    max_k = 0
    for j in range(GRID_SIZE):
        w = grid_weight(j)
        for block in blocks.values():
            a,b,c,d = block.terminal_masses(w)
            assert a==d and b==c and 0 < 3*(a-b) < a+b
            max_k = max(max_k,F(a-b,a+b))
            positive += 1
    for r in (47,48):
        block = blocks[r,0]
        for j, expected_count in enumerate((2,1)):
            hist = block.histograms[j]
            assert hist[6]==expected_count and all(k==6 or k>=18 for k in hist)
        probabilities = []
        for j in (0,1):
            ground = [LOCAL_BITS[i] for i in range(j,64,4) if block.losses[i]==6]
            probabilities.append([F(sum(bits[k] for bits in ground),len(ground)) for k in range(7)])
        gap = sum(n*abs(a-b) for n,a,b in zip((40,40,r,2,6,6,4),*probabilities,strict=True))
        assert gap==12 and 12-36*F(16,4**12) > F(119,10)
    t = F(33,100)
    independent_error = F(3,4)*F(2,3)*F(119,10)/146 * F(4,9)*t*t/(1+t*t/3)
    assert independent_error > F(19,10000)
    assert 0 < 1-3*max_k < F(1,2**90)
    weak_tests = 0
    for middle,excess in product((49,50),(2,40)):
        counts = [((40+excess)//2,(40-excess)//2)]*2+[(4,0),(3,1),(4,0),(0,4),(middle,0)]
        weak = Diamond(range(6),tuple(range(7)),dict(enumerate(counts)))
        for w in (F(255,256),F(31,32),F(15,16),F(7,8),F(1,2),F(1,256)):
            a,b,c,d = weak.terminal_masses(w)
            assert a==d and b==c and 0 < 850*(a-b) < a+b
            weak_tests += 1
    return positive, float(1-3*max_k), float(independent_error), weak_tests


def rank_probabilities(cuts):
    return [b-a for a,b in zip((F(0),*cuts),(*cuts,F(1)),strict=True)]


def envelope_and_stationarity():
    graph = nx.complete_graph(4)
    edges = sorted(graph.edges)
    tables = dict(zip(edges,((2,1),(1,2),(4,3),(5,4),(3,4),(2,1)),strict=True))
    kernels = [PairUpdate(e,graph,tables) for e in edges]
    rates = [list(product(enumerate(rank_probabilities(k.first)),
                          enumerate(rank_probabilities(k.second)))) for k in kernels]
    stationary = {}
    for word in product(range(2),repeat=4):
        stationary[word] = prod(values[word[a]^word[b]] for (a,b),values in tables.items())
    output = Counter()
    comparisons = 0
    for word in product((-1,0,1),repeat=4):
        expected = 0
        for kernel,ranks in zip(kernels,rates,strict=True):
            for (a,pa),(b,pb) in ranks:
                spins = dict(enumerate(word))
                kernel.update(spins,(a,b))
                actual = tuple(spins.values())
                expected += pa*pb*actual.count(-1)/len(edges)
                if -1 not in word:
                    output[actual] += stationary[word]*pa*pb/len(edges)
                else:
                    free = [i for i,v in enumerate(word) if v==-1]
                    for bits in product(range(2),repeat=len(free)):
                        other = dict(enumerate(word)) | dict(zip(free,bits))
                        kernel.update(other,(a,b))
                        assert all(actual[i]==-1 or actual[i]==v for i,v in other.items())
                        comparisons += 1
        assert expected <= (1-F(1,3*len(edges)))*word.count(-1)
    assert output == stationary
    return len(stationary),3**4,comparisons


def triangle_expansion(base):
    graph = nx.Graph()
    for v in base:
        ports = [(v,w) for w in sorted(base[v])]
        graph.add_edges_from(combinations(ports,2))
        graph.add_edges_from(((v,w),(w,v)) for w in base[v])
    return nx.convert_node_labels_to_integers(graph,ordering="sorted")


def matched_controls(rng):
    base = triangle_expansion(truncated_torus(4))
    assert set(dict(base.degree()).values())=={3} and not nx.check_planarity(base)[0]
    groups = decorate(base)
    triangles = {tuple(sorted((a,b,c))) for a,b in base.edges for c in set(base[a]) & set(base[b])}
    bad_edges = {t[:2] for t in triangles}
    ordered_edges = sorted(edge_key(a,b) for a,b in base.edges)
    twisted = {group[0] for edge,group in zip(ordered_edges,groups,strict=True) if edge in bad_edges}
    assert len(twisted)==len(triangles)==len(base)//3
    n = 30*(len(base)+4*len(groups))
    gauge = [rng.randrange(2) for _ in range(n//30)]
    reports = []
    for far in (False,True):
        records = records_for(groups,far,True,twisted)
        degrees = Counter(v for e,_ in records for v in e)
        assert len(records)==(26*n+24)//25 and max(degrees.values())==120
        records = [(e,s ^ gauge[e[0]] ^ gauge[e[1]]) for e,s in records]
        order = list(range(n))
        rng.shuffle(order)
        bundles = [sum(1<<v for v in order[i:i+30]) for i in range(0,n,30)]
        masks = [((bundles[a]|bundles[b]),s) for (a,b),s in records]
        assert all(mask.bit_count()==60 for mask,_ in masks)
        rng.shuffle(masks)
        curve = SignedBlockCurve.from_masks(masks)
        try:
            DiamondBulkLaw.from_masks(masks)
        except ValueError as err:
            assert "too many base vertices" in str(err)
        else:
            raise AssertionError("every surviving block should transmit on the large graph")
        lo,hi = curve.integrated_interval()
        assert hi-lo < F(12,10000)
        assert hi < F(120193,10**6) if not far else lo > F(123048,10**6)
        assert len(curve.parents)==len(base)
        at = F(1,256)
        tables = curve.tables(at)
        assert all(a!=b for a,b in tables.values())
        hidden_triangles = {tuple(sorted((a,b,c))) for a,b in curve.graph.edges
                            for c in set(curve.graph[a]) & set(curve.graph[b])}
        assert len(hidden_triangles)==len(triangles)
        for triangle in hidden_triangles:
            signs = [tables[e][0] < tables[e][1] for e in combinations(triangle,2)]
            assert sum(signs)%2==1
        reports.append((len(curve.blocks),len(hidden_triangles),len(masks),float(lo),float(hi)))
    return len(base),n,reports


def finite_reader(rng):
    groups = decorate(nx.cycle_graph(3))
    records = records_for(groups,False,False)
    curve = SignedBlockCurve(records)
    enumerated = DiamondBulkLaw(records)
    positive = SignedBlockCurve([(edge,0) for edge,_ in records])
    try:
        positive.chain(F(1,256))
    except ValueError as err:
        assert "influence certificate" in str(err)
    else:
        raise AssertionError("the cold ferromagnetic transfer exceeds the supplied bound")
    for x in (F(1,2**32), F(1,7), F(1), F(3,2), F(2), F(7)**33):
        lo,hi = log2_interval(x)
        assert hi-lo <= F(1,256)
        n,d=x.numerator**256,x.denominator**256
        assert F(2)**int(256*lo) <= F(n,d) <= F(2)**int(256*hi)
    lo,hi = curve.integrated_interval()
    mass = enumerated.normalized_mass(F(1,256))
    exact = log2_interval(mass)
    assert lo <= -exact[1]/(8*len(records)) <= -exact[0]/(8*len(records)) <= hi
    gaps = []
    row_checks = 0
    for weight in (F(1),F(4,5),F(1,2),F(1,4),F(1,256)):
        chain = curve.chain(weight)
        parents = curve.parents
        states = list(product(range(2),repeat=len(parents)))
        wt = [prod(table[s[parents.index(a)]^s[parents.index(b)]] for (a,b),table in chain.tables.items())
              for s in states]
        for i in range(len(records)):
            edge,sign = curve.records[i]
            block,j = curve.lookup[edge]
            a,b = (parents.index(v) for v in block.vertices[:2])
            counts = [sum(v for s,v in zip(states,wt) if s[a]+2*s[b]==k) for k in range(4)]
            actual = block.failed(j,sign,weight,tuple(F(c,sum(wt)) for c in counts))
            assert actual == enumerated.failed(i,weight)
            row_checks += 1
            if weight==F(1,256):
                w = block.terminal_masses(weight)
                iso = block.failed(j,sign,weight,tuple(F(v,sum(w)) for v in w))
                gaps.append(abs(actual-iso))
        for _ in range(4):
            draw,count = chain.terminal_draw(rng)
            assert set(draw)==set(parents) and count>0
        assert chain.terminal_draw(rng,cap=1) is None
        assert 0 <= chain.row_estimate(0,rng) <= 1
    assert max(gaps)>F(47,1000)
    assert 0 <= chain.numerical_row(0,rng,F(1,4)) <= 1
    return row_checks, float(max(gaps)), 20


def geometry_controls():
    # A deterministic near-square matrix whose pair intersections are at most two.
    # Each 60-site row is the graph of a different low-degree polynomial over F_61.
    n = 60*61
    m = (26*n+24)//25
    masks = [sum(1 << (61*x+(a*x*x+b*x+c)%61) for x in range(60))
             for a,b,c in product(range(2),range(61),range(61))][:m]
    # Each site belongs to 61 lines and at most two selected parabolas.
    sizes = Counter()
    for mask in masks:
        while mask:
            bit = mask & -mask
            sizes[bit.bit_length()-1] += 1
            mask ^= bit
    assert min(sizes.values()) >= 61 and max(sizes.values()) <= 63
    pairs = sum(1 for a,b in combinations(masks,2) if (a & b).bit_count() <= 2)
    assert pairs==m*(m-1)//2
    try:
        SignedBlockCurve.from_masks([(v,0) for v in masks])
    except ValueError as err:
        assert "two identifiable groups" in str(err)
    else:
        raise AssertionError("accepted sixty separately occurring columns per row")
    tight = [15 | (((1<<56)-1) << (4+56*i)) for i in range(128)]
    assert all((a&b).bit_count()==4 for a,b in combinations(tight,2))
    assert max(v.bit_length() for v in tight)==(56*128+4)
    graph_count = 0
    for graph in nx.graph_atlas_g():
        if len(graph)<3 or not nx.is_connected(graph):
            continue
        core=nx.k_core(graph,k=2)
        if not core:
            assert len(graph.edges)==len(graph)-1
            continue
        g=int(nx.girth(core))
        l=(g-1)//2
        vertices,edges=len(core),len(core.edges)
        components=nx.number_connected_components(core)
        assert (2*edges-vertices)**l <= vertices**(l+1)
        assert components*g<=vertices
        assert len(graph.edges)-len(graph)+1==edges-vertices+components
        graph_count += 1
    return n,m,pairs,len(tight),graph_count


def native_restrictions(rng, decorated):
    """Decode both matched signed restrictions from one independently relabeled print."""
    groups = decorate(nx.complete_bipartite_graph(3,3))
    edges = [e for group in groups for e in group]
    copies = 16
    raw = printed_bundle_rows(edges,copies,dict.fromkeys(edges,8))
    blocks = print_native(raw,decorated)[2]
    printed,relabel = transformed([row for block in blocks for row in block],rng)
    del blocks
    reader = NativePlanePairs(printed)
    full = copies*len(edges)
    original = {frozenset(names):j for j,names in enumerate(reader.bundles)}
    to_read = {v:original[frozenset(abs(relabel[full+1+30*v+j]) for j in range(30))]
               for v in range(len(original))}
    sites = {v:i for i,v in enumerate(reader.checks.sites)}
    masks = [sum(1 << sites[abs(v)] for v in reader.checks.slots[p]) for p in reader.checks.pivots]
    pool = defaultdict(list)
    for i,e in enumerate(reader.edges):
        pool[e,(reader.target>>i)&1].append(i)
    assert set(map(len,pool.values()))=={8}
    gauge = [rng.randrange(2) for _ in reader.bundles]
    for far in (False,True):
        used = Counter()
        ids = []
        for (x,y),s in records_for(groups,far,False,(groups[0][0],)):
            a,b = edge_key(to_read[x],to_read[y])
            key = (a,b),s ^ gauge[a] ^ gauge[b]
            ids.append(pool[key][used[key]])
            used[key] += 1
        rng.shuffle(ids)
        records=[(masks[i],(reader.target>>i)&1) for i in ids]
        yield printed, reader, len(sites), far, ids, records


def physical(rng,decorated):
    scopes,reports = [],[]
    for printed,reader,site_count,far,ids,records in native_restrictions(rng,decorated):
        curve=SignedBlockCurve.from_masks(records)
        scopes.append(sorted(m for m,_ in records))
        occurrences=Counter()
        for j,i in enumerate(ids):
            for v in reader.edges[i]:
                occurrences[v] |= 1<<j
        to_hidden={v:j for j,v in enumerate(sorted(occurrences,key=occurrences.get))}
        lo,hi=curve.integrated_interval(bits=10)
        assert hi < F(12162,100000) if not far else lo > F(12162,100000)
        exact_mass = DiamondBulkLaw.from_masks(records).normalized_mass(F(1,256))
        ex_lo,ex_hi = log2_interval(exact_mass)
        assert lo <= -ex_hi/(8*len(ids)) <= -ex_lo/(8*len(ids)) <= hi
        assert (hi-lo)/2 < F(12,10000)
        chain=curve.chain(F(1,4))
        cycle_parities = []
        for cycle in nx.cycle_basis(curve.graph):
            cycle_edges = [edge_key(v,cycle[i-1]) for i,v in enumerate(cycle)]
            negative = sum(chain.tables[e][0] < chain.tables[e][1] for e in cycle_edges)
            cycle_parities.append(negative % 2)
        assert 1 in cycle_parities
        parents,steps=chain.terminal_draw(rng)
        spins=chain.completed_spins(parents,rng)
        high=fill_named_high_bits(records,site_count,spins,rng)
        for i,(mask,_) in zip(ids,records,strict=True):
            a,b=reader.edges[i]
            assert (high & mask).bit_count()%2 == spins[to_hidden[a]]^spins[to_hidden[b]]
        loss,word=reader.word({v:spins[j] for v,j in to_hidden.items()})
        assert loss==literal_score(printed,word)==0
        reports.append((len(ids),float(lo),float(hi),steps,loss))
    assert scopes[0]==scopes[1]
    return len(printed),reports


if __name__=="__main__":
    rng=Random(672310)
    print("Exact grid transfers, one-site slack and minimum isolated-row error",local_tables())
    print("Stationary states, partial states and coupled history inclusions",envelope_and_stationarity())
    print("Exact included-row probabilities, single-row isolation error and perfect draws",finite_reader(rng))
    print("Connected transmitting base, high sites and matched opposite risk intervals",matched_controls(rng))
    print("Linear-scope sites, rows, verified pair intersections, sharp stars and graphic excess tests",
          geometry_controls())
    for decorated in (False,True):
        print("Shuffled native clauses, included rows, risk intervals, CFTP horizons and true losses",
              physical(rng,decorated))
