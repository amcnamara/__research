"""Check local pin elimination, a genuine grid discrepancy, and whole-block support bounds."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from check_bulk_temperature_on_frustrated_nonplanar_stars import decorate, truncated_torus
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from contracting_private_sat_blocks_with_weak_terminal_couplings import log2_interval
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from full_temperature_marginals_on_signed_diamonds import LOCAL_BITS
from grouped_tree_selection import insert, rank
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from summing_local_parity_sectors_on_the_full_retained_sat_matrix import LocalSectorCurve, marked_scopes
from synthesizing_pauli_clause_updates import binary_system, parity
from three_bit_rows_on_connected_native_fano_stars import balanced_star_clauses
from transporting_one_pinned_sector_of_the_retained_sat_law import image


def transfers(r, connector, pin_counts, far):
    result = [Counter(),Counter()]
    frozen = [Counter(),Counter()]
    for x,bits in enumerate(LOCAL_BITS):
        if x & 1:
            continue
        counts = connector,connector,r,2,6,-6,4
        loss = sum(abs(v)*(int(v<0)^b) for v,b in zip(counts,bits,strict=True))
        if far:
            loss += ((connector-2)//2)*sum(1-2*b for b in bits[:2])
        arm_delta = sum(1-2*(b ^ int(v<0)) for v,b in zip(counts[4:],bits[4:],strict=True))
        side = x >> 1 & 1
        frozen[side][loss] += 1
        for z in range(8):
            changed = loss+sum(pin_counts[j]+arm_delta for j in indices(z))
            result[side][changed] += 1
    return result,frozen


def bernstein_counts(histograms,coefficients):
    """Coefficient signs after substituting w=x/(1+x) in the desired polynomial."""
    degree = max(max(h) for h in histograms)
    original = [sum(c*h[j] for c,h in zip(coefficients,histograms,strict=True))
                for j in range(degree+1)]
    return [sum(coefficient*comb(degree-j,k-j) for j,coefficient in enumerate(original[:k+1]))
            for k in range(degree+1)]


def continuous_certificate():
    tests = atoms = 0
    for r,c in ((8,8),(47,40),(48,40)):
        for u in (range(1) if r==8 else range(4)):
            pins = (4,4,4) if r==8 else (16,)*u+(15,)*(3-u)
            for far in (False,True):
                summed,ref = transfers(r,c,pins,far)
                for h in (summed,ref):
                    for coefficients in ((1,-1),(-1,2)):
                        values = bernstein_counts(h,coefficients)
                        assert min(values)>=0 and max(values)>0
                        tests += len(values)
                    atoms += sum(map(lambda z:sum(z.values()),h))
    endpoint = F(3,8*193)*(1-F(1,2**95))
    grid = endpoint-F(2,4096)
    assert grid>F(12,10000)
    return tests,atoms,float(endpoint),float(grid)


def three_marks(base, large, far, twist=()):
    groups = decorate(base)
    n = 30*(len(base)+4*len(groups))
    copies = 1190440 if large else 32
    added = 4*(copies//16)
    unit = (1 << 30)-1
    scope = {e:((unit << (30*e[0])) | (unit << (30*e[1]))) for group in groups for e in group}
    full = {row:copies for row in scope.values()}
    marks, fresh, records = [],[],[]
    for i,group in enumerate(groups):
        r = 47+int(i < (3*len(groups)+4)//5) if large else 8
        c = 40 if large else 8
        triangle = group[4:]
        verts = {v for e in triangle for v in e}
        footprint = sum(((1 << 15)-1) << (30*v) for v in verts)
        local = []
        for _ in range(3):
            extras = ((1 << 15)-1) << n
            n += 15
            fresh.append(extras)
            pin = footprint | extras
            local.append(pin)
            full[pin] = added
            for e in triangle:
                full[scope[e]] -= added
                full[scope[e] ^ pin] = added
        marks.extend(local)
        for j,(edge,count) in enumerate(zip(group,(c,c,r,2,6,6,4),strict=True)):
            for k in range(count):
                wrong = (j==5) or (far and j<2 and k<(c-2)//2)
                mask = scope[edge]
                if j>=4 and k<3:
                    mask ^= local[k]
                records.append((mask,int(wrong) ^ int(i in twist and j==0)))
    missing = 3*copies-4*added
    if len(fresh)%4 == 0:
        for i in range(0,len(fresh),4):
            full[sum(fresh[i:i+4])] = missing
    else:
        assert missing%16 == 0
        for i in range(len(fresh)):
            pad = sum(fresh[(i+j) % len(fresh)] for j in range(4))
            full[pad] = full.get(pad,0)+missing//4
    pinrows = (26*n+24)//25-len(records) if large else 4*len(marks)
    each,extra = divmod(pinrows,len(marks))
    for j,p in enumerate(marks):
        records.extend([(p,0)]*(each+int(j<extra)))
    deg = Counter()
    for mask,number in full.items():
        assert mask.bit_count()==60 and number%4==0 and number>0
        deg.update({v:number for v in indices(mask)})
    assert len(deg)==n and set(deg.values())=={3*copies}
    assert Counter(records) <= Counter({(m,s):k//2 for m,k in full.items() for s in (0,1)})
    return full,records,n,groups,marks,scope


def check_mark_ranks(groups,marks,scopes,records):
    masks = set(row for row,_ in records)
    first_fano = []
    for j,edges in enumerate(groups):
        a,b,c = [scopes[e] for e in edges[4:]]
        assert a^b == c
        for f in marks[3*j:3*j+3]:
            family = {a,b,c,f,f^a,f^b,f^c}
            assert family<=masks and rank(family)==3 and len(family)==7
        first_fano += [a,b,marks[3*j]]
    assert rank(first_fano)==3*len(groups)
    return len(marks)


def large_control(rng):
    base = truncated_torus(4)
    edges = len(base.edges)
    reports = []
    for far in (False,True):
        full,records,n,groups,marks,scopes = three_marks(base,True,far,range(0,edges,5))
        degree = Counter(v for row,_ in records for v in indices(row))
        assert max(degree.values())==120 and n==185*edges and len(records)==(26*n+24)//25
        count = check_mark_ranks(groups,marks,scopes,records)
        gauge = rng.getrandbits(n)
        records = [(row,s ^ parity(row & gauge)) for row,s in records]
        rng.shuffle(records)
        pins,b = marked_scopes(records,{15,16})
        assert set(pins)==set(marks) and b==image(pins,gauge)
        model = LocalSectorCurve(records,n,pins,b,3)
        assert len(model.by_edge)==edges and all(len(t.pins)==3 for t in model.by_edge.values())
        lo,hi = model.integrated_interval(8)
        assert hi<F(12162,100000) if not far else lo>F(12162,100000)
        assert hi-lo<F(24,10000)
        cold = model.chain(F(1,256))
        assert 0<cold.max_influence<F(1,3)
        high,horizon = model.draw(cold,rng)
        reports.append((len(records),len(full),sum(full.values()),count,edges,n,
                        float(lo),float(hi),horizon,(image(pins,high)^b).bit_count()))
    return reports


def small_native(rng,decorated):
    base = nx.complete_graph(4)
    full,_,n,groups,marks,scopes = three_marks(base,False,False)
    batch = [mask for mask,num in full.items() for _ in range(num//4)]
    originals = balanced_star_clauses(batch,copies=4)
    total = sum(full.values())
    printed,rename = transformed([r for block in print_native(originals,decorated)[2] for r in block],rng)
    recovered,kind,mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(recovered)
    where = {v:j for j,v in enumerate(checks.sites)}
    to_read = [1 << where[abs(rename[total+1+i])] for i in range(n)]
    translated = {m:row_sum(to_read,m) for m in full}
    rhs = odd_target(checks.model.rows,checks.pivots)
    named = [(sum(1 << where[abs(v)] for v in checks.slots[p]), rhs>>i & 1)
             for i,p in enumerate(checks.pivots)]
    pool = defaultdict(list)
    for i,address in enumerate(named):
        pool[address].append(i)
    gauge = rng.getrandbits(n)
    results = []
    for far in (False,True):
        _,records,_,_,_,_ = three_marks(base,False,far,(0,3))
        count = check_mark_ranks(groups,marks,scopes,records)
        used = Counter()
        ids = []
        for m,s in records:
            key = translated[m],s ^ parity(translated[m]&gauge)
            ids.append(pool[key][used[key]])
            used[key] += 1
        rng.shuffle(ids)
        received = [named[i] for i in ids]
        pins,reference = marked_scopes(received,{4})
        model = LocalSectorCurve(received,n,pins,reference,3)
        assert count==len(pins)==3*len(groups)
        try:
            LocalSectorCurve(received,n,pins,reference,2)
        except ValueError as err:
            assert "local enumeration" in str(err)
        else:
            raise AssertionError("hidden block retained three independent pin coordinates")
        # Sum all terminal assignments independently of the chain. Compare to the local formula.
        w = F(1,4)
        tabs = model.tables(w)
        positions = {v:j for j,v in enumerate(model.parents)}
        def joint_factor(word):
            return prod(val[parity(word & ((1 << positions[a]) | (1 << positions[v])))]
                        for (a,v),val in tabs.items())
        sums = [joint_factor(i) for i in range(1 << len(model.parents))]
        assert all(v>0 for v in sums)
        for edge,t in model.by_edge.items():
            assert min(t.histograms[0])<=max(t.support)
            direct = [sum(w**k*num for k,num in h.items()) for h in t.histograms]
            assert tuple(y/w.denominator**max(t.support) for y in map(F,t.terminal_masses(w)))==tuple(direct)
            variants = transfers(8,8,(4,4,4),far)[0]
            expected = sorted(tuple(sorted(h.items())) for h in variants)*2
            assert sorted(tuple(sorted(h.items())) for h in t.histograms)==sorted(expected)
        chain = model.chain(w)
        local_means = []
        assignments = [{v:word>>j & 1 for v,j in positions.items()} for word in range(len(sums))]
        for i in range(len(received)):
            local_means.append(sum(s*model.row_given_terminals(i,term,w)
                                   for term,s in zip(assignments,sums,strict=True))/sum(sums))
        direct = 0
        for term,weight in zip(assignments,sums,strict=True):
            for t in model.by_edge.values():
                a,b = t.vertices[:2]
                h = t.histograms[term[a]+2*term[b]]
                direct += weight*sum(k*n*w**k for k,n in h.items())/sum(n*w**k for k,n in h.items())
        assert sum(local_means) == direct/sum(sums)
        assert 0<=model.row_estimate(chain,0,Random(63178),F(1,10))<=1
        high,horizon = model.draw(chain,rng)
        exterior = {v:1 ^ (high>>j & 1) for v,j in where.items()}
        old = optimal_word(checks.model.rows,exterior)
        cost = literal_score(recovered,old)
        word = _physical_word(printed,recovered,kind,mapping,old,cost)
        assert literal_score(printed,word)==cost
        assert all((word[abs(mapping[v])] ^ (mapping[v]<0))==z for v,z in exterior.items())
        lo,hi = model.integrated_interval(6)
        cold = F(1,256)
        z = sum(prod(t.terminal_masses(cold)[(word>>positions[x]&1)+2*(word>>positions[y]&1)]
                     for (x,y),t in model.by_edge.items()) for word in range(1 << len(model.parents)))
        denom = (1 << (len(model.parents)+sum(4+len(t.pins) for t in model.by_edge.values())))
        denom *= prod(256**max(t.support) for t in model.by_edge.values())
        x,y=log2_interval(F(z,denom),6)
        assert lo<=-y/(8*len(records))<=-x/(8*len(records))<=hi
        warm, warm_horizon = model.draw(model.chain(F(3,4)),rng)
        warm_marks = (reference ^ image(pins,warm)).bit_count()
        assert warm_marks > 0
        warm_old = optimal_word(checks.model.rows,{v:1^(warm>>j&1) for v,j in where.items()})
        warm_cost = literal_score(recovered,warm_old)
        warm_word = _physical_word(printed,recovered,kind,mapping,warm_old,warm_cost)
        assert literal_score(printed,warm_word)==warm_cost and warm_horizon>0
        results.append((len(received),cost,horizon,len(pins),(reference^image(pins,high)).bit_count(),
                        warm_cost,warm_marks))
    return len(printed),results



def private_support_decomposition(blocks):
    """Return all intrinsic, repeated-pair and terminal dimensions from the local truth tables."""
    intrinsic = total_rows = 0
    features = defaultdict(list)
    for width, pair, states in blocks:
        diffs = [x ^ possibilities[0] for possibilities in states for x in possibilities[1:]]
        _, candidates = binary_system([(x,0) for x in diffs],width)
        independent = {}
        for mask in candidates:
            table = [parity(mask & possibilities[0]) for possibilities in states]
            a,b = table[0]^table[1],table[0]^table[2]
            coeff = a | (b << 1) | (parity(sum(t << j for j,t in enumerate(table))) << 2)
            if insert(independent,coeff):
                features[pair].append((coeff,mask << total_rows))
        intrinsic += len(candidates)-len(independent)
        total_rows += width
    graph_edges = []
    pair_checks = []
    total_weight = sum(lift.bit_count() for records in features.values() for _,lift in records)
    assert total_weight <= 3*total_rows
    for (u,v),records in features.items():
        basis = {}
        chosen = []
        for coeff,lift in sorted(records,key=lambda item:item[1].bit_count()):
            if insert(basis,coeff):
                chosen.append((coeff,lift))
            else:
                other = next(p for p in range(1 << len(chosen)) if
                             row_sum([x for x,_ in chosen],p)==coeff)
                check = lift ^ row_sum([x for _,x in chosen],other)
                assert 0 < check.bit_count() <= 4*lift.bit_count()
                pair_checks.append(check)
        nonlinear = next(((x,y) for x,y in chosen if x&4),None)
        for x,y in chosen:
            if nonlinear and (x,y)==nonlinear:
                continue
            if x&4:
                x ^= nonlinear[0]
                y ^= nonlinear[1]
            assert 1<=x<=3
            edge = (1 << u if x&1 else 0) | (1 << v if x&2 else 0)
            graph_edges.append((edge,y))
    assert sum(mask.bit_count() for _,mask in graph_edges)<=2*total_weight
    _,cycles = fundamental([edge for edge,_ in graph_edges])
    cross = [row_sum([mask for _,mask in graph_edges],c) for c in cycles]
    return intrinsic,pair_checks,cross



def named_atoms(rng):
    hits = 0
    # On one genuine six-vertex terminal block, compare the lifted atom weights across all raw words.
    pairs = ((0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5))
    global_masks = [(1 << u) | (1 << v) for u,v in pairs]
    for m in range(1,4):
        n = 6+m
        pins = [((1 << (6+j)) | (1 << 2) | (1 << 5)) for j in range(m)]
        for b in range(1 << m):
            labels = [rng.randrange(2) for _ in pairs]
            rows = [(p,(b>>j)&1) for j,p in enumerate(pins)]
            rows += [(mask,labels[k]) for k,mask in enumerate(global_masks) for _ in range(12)]
            rows += [(global_masks[j+2] ^ p,rng.randrange(2)) for j,p in enumerate(pins)]
            rng.shuffle(rows)
            curve = LocalSectorCurve(rows,n,pins,b,3)
            table, = curve.by_edge.values()
            # Identify ordinary names by their literal projected columns.
            occurrences = {j:sum(((mask>>j)&1)<<i for i,(mask,_) in enumerate(curve.nonconstant))
                           for j in range(6)}
            names = sorted(occurrences,key=occurrences.get)
            for raw in range(1 << n):
                states = sum((raw>>names[v]&1) << k for k,v in enumerate(table.vertices))
                z = image(pins,raw) ^ b
                states |= sum((z>>v&1) << (6+j) for j,v in enumerate(table.pins))
                assert table.losses[states] == sum(parity(raw & row) ^ s for row,s in rows)
                hits += 1
    return hits

def arbitrary_blocks(rng):
    cases = words = outside = 0
    for size in (2,3,4):
        for trial in range(64):
            blocks = []
            for j in range(size+1):
                pair = tuple(sorted(rng.sample(range(size),2)))
                width = 1+(trial+j)%3
                states = [tuple(sorted({rng.randrange(1 << width)
                                        for _ in range(1+(trial+j+k)%3)})) for k in range(4)]
                blocks.append((width,pair,states))
            # Each latent assignment has positive probability and all local Cartesian choices occur.
            union = set()
            for term in range(1 << size):
                options = [states[(term>>u&1)+2*(term>>v&1)] for _,(u,v),states in blocks]
                for local in product(*options):
                    acc = shift = 0
                    for word,(n,_,_) in zip(local,blocks,strict=True):
                        acc |= word << shift
                        shift += n
                    union.add(acc)
            first = min(union)
            diffs = [x ^ first for x in union]
            internal,paired,cycles = private_support_decomposition(blocks)
            m = sum(n for n,_,_ in blocks)
            assert m-rank(diffs) == internal+len(paired)+len(cycles)
            assert rank(paired+cycles)==len(paired)+len(cycles)
            assert all(not parity(c&x) for x in diffs for c in paired+cycles)
            cases += 1
            words += len(union)
            outside += len(paired)
    # A common nonlinear pair product can cancel between distinct one-row blocks.
    f = ((0,),(0,),(0,),(1,))
    assert private_support_decomposition([(1,(0,1),f)]*2)==(0,[3],[])
    for subset in range(1,128):
        fields = [j+1 for j in range(7) if subset>>j&1]
        tables = [tuple((parity(x & val),) for x in (0,1,2,7)) for val in fields]
        internal,checks,cycles = private_support_decomposition([(1,(0,1),t) for t in tables])
        assert internal == 0 and len(checks)+len(cycles) == len(fields)-rank(fields)
    fields = [1,2,4,7]
    tables = [tuple((parity(x & val),) for x in (0,1,2,7)) for val in fields]
    assert private_support_decomposition([(1,(0,1),t) for t in tables]) == (0,[15],[])
    # If the terminal law excludes a word, even singleton linear outputs acquire global parity.
    assert rank([0,3])==1
    return cases,words,outside

if __name__ == "__main__":
    rng = Random(294123)
    print("Transformed polynomial coefficients, local assignments, integral and grid gap",continuous_certificate())
    print("All named word-to-local-table energy identities",named_atoms(Random(36421)))
    print("Arbitrary stochastic block systems, support words and repeated-pair checks",
          arbitrary_blocks(Random(57001)))
    print("Full-density records, scopes, full pivots, marks, necessary pins, sites, intervals and draws",
          large_control(rng))
    for decorated in (False,True):
        print("Physical clauses, retained counts, literal losses, horizons and sampled marks",
              small_native(rng,decorated))
