"""Literal transport identities, sparse syndrome detection, and both complete SAT prints."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from check_bulk_temperature_on_frustrated_nonplanar_stars import decorate, truncated_torus
from check_full_sat_temperature_with_nonzero_block_couplings import records_for
from check_rank_distance_from_graphs_on_whole_star_comparisons import transpose
from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from contracting_private_sat_blocks_with_weak_terminal_couplings import SignedBlockCurve, log2_interval
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from full_temperature_marginals_on_signed_diamonds import DiamondBulkLaw, edge_key
from grouped_tree_selection import rank
from high_girth_tables_for_balanced_pivot_sources import lift_table, optimal_word, ordinary_rows
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity
from transporting_one_pinned_sector_of_the_retained_sat_law import (
    PinnedRows, SectorTransport, image, localize_model_error,
)


def failures(records, word):
    return sum(parity(mask & word) ^ sign for mask, sign in records)


def exact_laws(rng):
    w = F(1, 4)
    rows = [(3, 0)]*3 + [(5, 0)]
    weights = [w**failures(rows, x) for x in range(8)]
    assert sum(p for x, p in enumerate(weights) if parity(x & 3))/sum(weights) == F(1,65)
    assert max(weights[x ^ 1]/weights[x] for x in range(8) if not parity(x & 3)) == F(1,16)
    pinned = PinnedRows(rows, 3, [3])
    assert pinned.pivots == (1,) and SectorTransport(pinned,w).envelopes == (1,F(1,64))
    words = envelopes = 0
    for n in range(1, 8):
        for s in range(min(n,3)+1):
            for repeat in range(4):
                pins = [(1 << j) | (rng.getrandbits(n-s) << s) for j in range(s)]
                b = rng.randrange(1 << s)
                rows = [(rng.randrange(1 << n), rng.randrange(2)) for _ in range(2*n)]
                rows += [(p, rng.randrange(2)) for p in pins]*2
                pinned = PinnedRows(rows, n, pins, b)
                costs = [sum(mask >> v & 1 for mask,_ in rows) for v in range(n)]
                candidates = [sum(costs[v] for v in vs) for vs in combinations(range(n),s)
                              if rank([image(pins,1 << v) for v in vs]) == s]
                assert min(candidates) == sum(costs[v] for v in pinned.pivots)
                for w in (F(1,256), F(3,7), F(1)):
                    transport = SectorTransport(pinned, w)
                    ref = [x for x in range(1 << n) if image(pins,x) == b]
                    true = [w**failures(rows,x) for x in range(1 << n)]
                    lo, hi = transport.partition_ratio
                    zratio = sum(true)/(len(transport.moves)*sum(true[x] for x in ref))
                    assert lo <= zratio <= hi
                    for delta, shift in enumerate(pinned.shifts):
                        assert transport.envelopes[delta] == max(true[x ^ shift]/true[x] for x in ref)
                        for x in ref:
                            assert failures(pinned.reduced,x) == failures(rows,x)
                            actual = true[x]*transport.envelopes[delta]*transport.acceptance(x,delta)
                            assert actual == true[x ^ shift] and pinned.in_reference(x ^ shift) == x
                            words += 1
                        envelopes += 1
    constant = PinnedRows([(0,1),(3,1),(3,0)],4,[3],1)
    t = SectorTransport(constant,F(1,256))
    draw = constant.exact_reference_draw(F(1,256))
    assert all(0 <= t.draw(draw,rng)[0] < 16 for _ in range(12))
    assert t.cold_integrated_interval() == (F(2,3), F(2,3))
    return words, envelopes


def rank_prices(rng):
    controls = equalities = 0
    for m in range(1,13):
        for j in range(18):
            edges = [rng.sample(range(6),2) for _ in range(m)]
            candidate = [(1 << i) | (1 << v) for i,v in edges]
            if j % 2:
                candidate = transpose(fundamental(candidate)[1],m)
            actual = [rng.randrange(32) if j % 3 else c ^ (rng.randrange(2) << 6)
                      for c in candidate]
            sites, kept, p, q, surviving = localize_model_error(actual,candidate)
            both = [x for x in range(1 << m) if not row_sum(actual,x) and not row_sum(candidate,x)]
            shared = len(both).bit_length()-1
            assert (p,q) == (m-rank(candidate)-shared,m-rank(actual)-shared)
            deg = max((sum(x >> a & 1 for x in actual) for a in range(8)),default=0)
            assert len(sites) == p and m-len(kept) <= deg*p
            assert (deg-1)*p+q >= m-rank(actual)-surviving
            assert max(p,q) <= rank([a ^ b for a,b in zip(actual,candidate,strict=True)])
            controls += 1
            equalities += int((deg-1)*p+q == m-rank(actual)-surviving)
    for h,g in product((2,3,8,32,128),(3,7,17)):
        marker = 1 << (h*g)
        candidate = [(1 << (i*g+j)) | (1 << (i*g+(j+1)%g)) for i in range(h) for j in range(g)]
        actual = [row ^ (marker if j % g == 0 else 0) for j,row in enumerate(candidate)]
        sites, kept, p, q, small = localize_model_error(actual,candidate)
        assert (sites,len(kept),p,q,small) == ((h*g,),h*(g-1),1,0,0)
        assert len(actual)-rank(actual) == h-1
        # Every dependency selects whole cycles, and its number of selected cycles is even.
        for a,b in combinations(range(min(h,8)),2):
            s = ((1 << g)-1)*((1 << (a*g))+(1 << (b*g)))
            assert not row_sum(actual,s) and s.bit_count() == 2*g
    return controls, equalities, 15



def printed_ranks(rng):
    # The full signed twenty-slot forest and the literal ternary table use different row labels.
    n, layers = 61, 4
    bank = tuple((1-2*(i%3 == 0))*(i+1) for i in range(60))
    stars = [bank, tuple(v+(60 if v>0 else -60) for v in bank)]
    table = []
    for _ in range(layers):
        offsets = rng.sample(range(n),60)
        table.extend(tuple((j+d) % n for d in offsets) for j in range(n))
    rows = ordinary_rows(lift_table(stars,[table],n))
    deg = Counter(abs(v) for row in rows for v in row)
    assert set(deg.values()) == {layers,30} and len(rows) == 60*n*layers
    comparisons = []
    for j in range(0,len(rows),30):
        block = rows[j:j+10] + rows[j+15:j+25]
        # The original constructor writes the two distinct exterior literals last.
        masks = [sum(1 << abs(v) for v in row[1:]) for row in block]
        comparisons.extend(masks[0] ^ x for x in masks[1:])
    counts = Counter(v for row in comparisons for v in indices(row))
    assert max(counts.values()) == 19*layers
    # Include the genuinely regular R10 core with signed K5 representation.
    edges = [((1 << a) | (1 << b) | 32) for a,b in combinations(range(5),2)]
    directions = 0
    for support in range(1 << len(edges)):
        true = [e | ((support >> j & 1) << 6) for j,e in enumerate(edges)]
        sites,kept,p,q,small = localize_model_error(true,edges)
        assert (p,q) in ((0,0),(1,0)) and len(sites) == p
        assert small == len(kept)-rank([edges[j] for j in kept])
        directions += 1
    return len(rows),len(comparisons),max(counts.values()),directions

def split_graph(base, which):
    groups = decorate(base)
    next_name = max(v for edges in groups for e in edges for v in e)+1
    marked = []
    for i in which:
        edges = list(groups[i])
        u, = set(edges[2]) & set(edges[4])  # The arm (t,u) moves to the alias.
        t, = set(edges[4])-{u}
        edges[4] = edge_key(t,next_name)
        groups[i] = tuple(edges)
        marked.append((u,next_name))
        next_name += 1
    extra = [(a[1],b[1]) for a,b in zip(marked[::2],marked[1::2],strict=True)]
    full = [e for group in groups for e in group]+marked+extra
    graph = nx.Graph(full)
    assert len(graph.edges) == len(full) and nx.is_connected(graph)
    assert set(dict(graph.degree()).values()) == {3}
    return groups, marked, full


def retained(groups, marked, n, far, large):
    values = records_for(groups,far,large,(groups[0][0],))
    increment = ((26*n+24)//25-len(values)) if large else 7*len(marked)
    per, remainder = divmod(increment,len(marked))
    assert not large or per in (31,32)
    for j,e in enumerate(marked):
        values.extend([(e,0)]*(per+int(j < remainder)))
    return values


def read_pins(records, n, counts):
    multiplicities = Counter(m for m,_ in records)
    pins = sorted(row for row,num in multiplicities.items() if num in counts)
    labels = defaultdict(set)
    for row,sign in records:
        if multiplicities[row] in counts:
            labels[row].add(sign)
    assert all(len(labels[p]) == 1 for p in pins)
    reference = sum(next(iter(labels[p])) << i for i,p in enumerate(pins))
    return PinnedRows(records,n,pins,reference)


def check_reference(pinned, weight):
    try:
        SignedBlockCurve.from_masks(pinned.records)
    except ValueError:
        pass
    else:
        raise AssertionError("uncontracted split arms passed direct diamond detection")
    sampler = pinned.exact_reference_draw(weight)
    for delta in range(1,1 << len(pinned.pins)):
        altered = PinnedRows(pinned.records,pinned.site_count,pinned.pins,pinned.reference ^ delta)
        try:
            altered.reference_curve().chain(weight)
        except ValueError as err:
            assert "one-third" in str(err)
        else:
            raise AssertionError("a switched arm should violate the reference influence test")
    return sampler


def physical(rng, decorated):
    groups, marked, full = split_graph(nx.complete_bipartite_graph(3,3), (0,4))
    raw = printed_bundle_rows(full,16,dict.fromkeys(full,8))
    printed, rename = transformed([row for block in print_native(raw,decorated)[2] for row in block],rng)
    reader = NativePlanePairs(printed)
    lookup = {frozenset(vs):v for v,vs in enumerate(reader.bundles)}
    count = len(full)*16
    external = {v:lookup[frozenset(abs(rename[count+1+30*v+j]) for j in range(30))]
                for v in range(len(lookup))}
    position = {v:j for j,v in enumerate(reader.checks.sites)}
    masks = [sum(1 << position[abs(v)] for v in reader.checks.slots[p]) for p in reader.checks.pivots]
    pool = defaultdict(list)
    for i,edge in enumerate(reader.edges):
        pool[edge, (reader.target >> i) & 1].append(i)
    assert set(map(len,pool.values())) == {8}
    gauge = [rng.randrange(2) for _ in lookup]
    reports = []
    for far in (False,True):
        ids = []
        used = Counter()
        for (x,y),sgn in retained(groups,marked,len(position),far,False):
            a,b = edge_key(external[x],external[y])
            key = (a,b),sgn ^ gauge[a] ^ gauge[b]
            ids.append(pool[key][used[key]])
            used[key] += 1
        rng.shuffle(ids)
        records = [(masks[i],reader.target >> i & 1) for i in ids]
        pinned = read_pins(records,len(position),{7})
        assert len(pinned.pins) == 2
        w = F(1,4)
        sampler = check_reference(pinned,w)
        law = SectorTransport(pinned,w)
        assert law.envelopes == tuple(w**(5*z.bit_count()) for z in range(4))
        # Direct partition sums of all four sectors, with no influence premise.
        cold = F(1,256)
        masses = []
        for delta in range(4):
            other = PinnedRows(records,len(position),pinned.pins,pinned.reference ^ delta)
            z = DiamondBulkLaw.from_masks(other.nonconstant).normalized_mass(cold)
            masses.append(cold**other.constant_loss*z)
        lo,hi = SectorTransport(pinned,cold).cold_integrated_interval(10)
        a,b = log2_interval(sum(masses)/4,10)
        assert lo <= -b/(8*len(records)) <= -a/(8*len(records)) <= hi
        assert sum(masses[1:])/sum(masses) < 3*cold**5
        high,trials = law.draw(sampler,rng)
        exterior = {v:1 ^ (high >> j & 1) for v,j in position.items()}
        old = optimal_word(reader.checks.model.rows, exterior)
        score = literal_score(reader.rows,old)
        word = _physical_word(printed,reader.rows,reader.kind,reader.mapping,old,score)
        assert literal_score(printed,word) == score
        for v,bit in exterior.items():
            name = reader.mapping[v]
            assert word[abs(name)] ^ (name<0) == bit
        spins = {v:sum(1 ^ exterior[u] for u in vs)%2 for v,vs in enumerate(reader.bundles)}
        assert all(parity(mask & high) == spins[a]^spins[b]
                   for (mask,_),i in zip(records,ids,strict=True) for a,b in [reader.edges[i]])
        reports.append((len(records),score,trials,float(sum(masses[1:])/sum(masses))))
    return len(printed), reports



def fano_layout(base, locations, large=False):
    groups = decorate(base)
    old = {edge for edges in groups for edge in edges}
    sites = 30*(1+max(v for edge in old for v in edge))
    bundle = lambda v: ((1 << 30)-1) << (30*v)
    edge_mask = {edge:bundle(edge[0]) | bundle(edge[1]) for edge in old}
    copies = 1190440 if large else 32
    special = 3*copies//4
    full = {edge_mask[edge]:copies for edge in old}
    pins, moves = [],{}
    for i in locations:
        arms = groups[i][4:7]
        vertices = {v for edge in arms for v in edge}
        pin = sum(((1 << 15)-1) << (30*v) for v in vertices) | (((1 << 15)-1) << sites)
        sites += 15
        pins.append(pin)
        full[pin] = special
        for edge,num in zip(arms,(1,3 if large else 2,1),strict=True):
            mask = edge_mask[edge]
            full[mask] -= special
            full[mask ^ pin] = special
            moves[edge] = pin,num
    assert all(row.bit_count() == 60 for row in full)
    loads = Counter()
    for row,mult in full.items():
        loads.update({v:mult for v in indices(row)})
    assert set(loads.values()) == {3*copies}
    old_records = records_for(groups,False,large)
    if not large:
        old_records = [item for item in old_records for _ in range(2)]
    count = ((26*sites+24)//25-len(old_records)) if large else 7*len(pins)
    take, extra = divmod(count,len(pins))
    if large:
        assert take in (15,16)
    records = [(p,0) for j,p in enumerate(pins) for _ in range(take+int(j<extra))]
    used = Counter()
    for edge,label in old_records:
        mask = edge_mask[edge]
        if edge in moves:
            pin,num = moves[edge]
            if used[edge] < num:
                mask ^= pin
                used[edge] += 1
        records.append((mask,label))
    multiplicity = Counter(row for row,_ in records)
    for i,pin in zip(locations,pins,strict=True):
        a,b,c = [edge_mask[edge] for edge in groups[i][4:7]]
        seven = {a,b,c,pin,a^pin,b^pin,c^pin}
        assert len(seven) == 7 and rank(seven) == 3
        assert all(multiplicity[row] for row in seven)
    degree = Counter(v for row,_ in records for v in indices(row))
    assert max(degree.values()) <= 128
    return full,records,sites,pins


def fano_printed(rng,decorated):
    full,records,n,_ = fano_layout(nx.complete_graph(4),(0,))
    original = []
    total = sum(full.values())
    pivot = 0
    for mask,copies in sorted(full.items()):
        sites = [total+1+i for i in indices(mask)]
        for copy in range(copies):
            pivot += 1
            flip = 1-2*(copy%2)
            for j in range(30):
                x = sites[2*j]*flip
                if copy >= copies//2 and j == 0:
                    x = -x
                original.append((pivot if j<15 else -pivot,x,-sites[2*j+1]*flip))
    printed,rename = transformed([r for block in print_native(original,decorated)[2] for r in block],rng)
    recovered,kind,mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(recovered)
    assert len(checks.sites) == n and len(checks.pivots) == total
    where = {v:j for j,v in enumerate(checks.sites)}
    names = [1 << where[abs(rename[total+1+i])] for i in range(n)]
    target = odd_target(checks.model.rows,checks.pivots)
    pool = Counter()
    for j,p in enumerate(checks.pivots):
        mask = sum(1 << where[abs(v)] for v in checks.slots[p])
        pool[mask,target >> j & 1] += 1
    by_mask = {mask:row_sum(names,mask) for mask in full}
    gauge = rng.getrandbits(n)
    measured = [(by_mask[mask],sign ^ parity(by_mask[mask] & gauge)) for mask,sign in records]
    assert not (Counter(measured)-pool)
    rng.shuffle(measured)
    pinned = read_pins(measured,n,{7})
    assert len(pinned.pins) == 1
    w = F(1,4)
    draw = check_reference(pinned,w)
    transport = SectorTransport(pinned,w)
    high,trials = transport.draw(draw,rng)
    exterior = {v:1 ^ (high>>j & 1) for v,j in where.items()}
    old = optimal_word(checks.model.rows,exterior)
    cost = literal_score(recovered,old)
    physical_word = _physical_word(printed,recovered,kind,mapping,old,cost)
    assert literal_score(printed,physical_word) == cost
    assert all((physical_word[abs(mapping[v])] ^ (mapping[v]<0)) == b for v,b in exterior.items())
    return len(printed),len(measured),cost,trials,transport.envelopes[1]


def several_fano_restrictions():
    base = truncated_torus(3)
    full,raw,n,marked = fano_layout(base,(0,2,4,6),True)
    assert len(raw)==(26*n+24)//25
    pinned = read_pins(raw,n,{15,16})
    assert set(pinned.pins) == set(marked)
    # Four vertex-disjoint labelled Fano restrictions force four independent attenuations.
    assert all(not a & b for a,b in combinations(marked,2))
    t = SectorTransport(pinned,F(1,256))
    assert sum(t.envelopes) < 1+F(1,2**75)
    pinned.reference_curve().chain(F(1,256))
    return len(raw),n,len(full),sum(full.values()),len(pinned.pins)

def full_density(rng):
    base = truncated_torus(4)
    groups, marked, full = split_graph(base,(0,3,5,7))
    size = 30*(1+max(v for e in full for v in e))
    order = list(range(size))
    rng.shuffle(order)
    bundles = [sum(1 << v for v in order[j:j+30]) for j in range(0,size,30)]
    reports = []
    for far in (False,True):
        raw = retained(groups,marked,size,far,True)
        degree = Counter(v for edge,_ in raw for v in edge)
        assert len(raw) == (26*size+24)//25 and max(degree.values()) <= 128
        masks = [(bundles[a] | bundles[b],s) for (a,b),s in raw]
        rng.shuffle(masks)
        pinned = read_pins(masks,size,{31,32})
        assert len(pinned.pins) == len(marked)
        t = SectorTransport(pinned,F(1,256))
        assert all(mask.bit_count() == 60 for mask,_ in masks)
        assert sum(t.envelopes) < 1+F(1,2**190)
        bounds = t.cold_integrated_interval(7)
        reports.append((len(raw),max(degree.values()),float(bounds[0]),float(bounds[1])))
    return size,reports


if __name__ == "__main__":
    rng = Random(672318)
    print("Named atom equalities and exact extremal sector weights",exact_laws(rng))
    print("Directional rank comparisons, equalities, sharp cycle families",rank_prices(rng))
    print("Printed ternary rows, slot comparisons, maximum degree and regular signs",printed_ranks(Random(7561)))
    for decorated in (False,True):
        print("Shuffled physical row count, retained scores, true-word losses, trials and rare mass",
              physical(rng,decorated))
    for decorated in (False,True):
        print("Nonregular native rows, retained rows, named-word loss, trials and switched upper ratio",
              fano_printed(Random(19380+decorated),decorated))
    print("Extensive-parameter Fano rows, sites, scope kinds, full pivots and necessary pins",
          several_fano_restrictions())
    print("Full-density named sites, both retained counts, degrees and cold intervals",full_density(rng))
