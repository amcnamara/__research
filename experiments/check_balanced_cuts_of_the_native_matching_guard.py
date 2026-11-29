"""Check arbitrary cuts, all local exterior types and the sharp variable-gate power."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from balanced_cuts_of_the_native_matching_guard import (
    NativeBags,normalized_energy_shape,square_order,squared_minor_sum)
from coherent_named_orientations_on_guarded_covers import flat_paired_cover
from local_terms_on_guarded_matching_covers import opposed_literal_word,source_clauses
from sampler_cut_mixtures import mgg_edges
from sampling_the_full_weighted_guard_cover import NativeGuard


def excess(energy,distinguished):
    e,f = energy
    i = distinguished
    best = min(min(e[i]+f[j],f[i]+e[j]) for j in range(3) if j!=i)
    return best-2*min(map(min,energy))


def pair_tables():
    rows = source_clauses(flat_paired_cover(2))
    g = NativeBags(rows,6)
    shapes = {}
    visited = Counter()
    gate_witnesses = set()
    for edge in g.edges:
        v,p = edge
        c = g.law.pairs[edge]
        domains = g.exterior_domains(edge)
        peak = 0
        for values in product(*(range(size) for _,size in domains)):
            exterior = {site:b for (site,_),b in zip(domains,values,strict=True)}
            e = g.pair_energy(edge,exterior)
            i = c.position
            for j in range(3):
                if j!=i:
                    assert abs(e[0][i]+e[1][j]-e[1][i]-e[0][j])==2*c.weight
            power = excess(e,i)
            assert 0<=power<=17
            shape = normalized_energy_shape(e)
            if shape in shapes:
                assert shapes[shape]==power
            shapes[shape] = power
            peak = max(power,peak)
            visited[c.weight] += 1
        if v in range(0,18,3) and c.weight==1 and peak==17:
            gate_witnesses.add(v)
    assert len(gate_witnesses)==6
    for beta in (2,256):
        odds = Fraction(1,1<<beta)
        smallest = Fraction(1)
        for shape,power in shapes.items():
            delta = squared_minor_sum(shape,beta)
            assert odds**power/144<=delta<=2*odds**power
            smallest = min(smallest,delta)
        assert odds**17/144<=smallest<=2*odds**17
        print("least tested conditional determinant, beta and dyadic bracket exponent",
              beta,(smallest.denominator//smallest.numerator).bit_length()-1,flush=True)
    return len(shapes),visited


def actual_word_ratios():
    rows = source_clauses(flat_paired_cover(2))
    g = NativeBags(rows,6)
    target = NativeGuard(rows,6)
    offset = target.parent.width
    rng = Random(8934)
    out = 0
    for edge in rng.sample(g.edges,20):
        x,p = edge
        word = sum(rng.randrange(2)<<v for v in target.factors.source.shared)
        choices = [rng.randrange(3) for _ in target.contacts]
        exterior = {v:((word>>v)&1) if size==2 else choices[v-offset]
                    for v,size in g.exterior_domains(edge)}
        table = g.pair_energy(edge,exterior)
        difference = None
        for a,b in product(range(2),range(3)):
            word = (word&~(1<<x))|(a<<x)
            choices[p-offset] = b
            cost = target.energy(word,choices)
            if difference is None:
                difference = cost-table[a][b]
            assert cost-table[a][b]==difference
            out += 1
    return out


def joint_native_exterior():
    rows,n = square_order(2)
    g = NativeBags(rows,n)
    native = NativeGuard(rows,n,0)
    rng = Random(62761)
    x = sum(rng.randrange(2)<<v for v in native.factors.source.shared)
    choices = [rng.randrange(3) for _ in native.contacts]
    offset = native.parent.width
    cut = set(rng.sample(sorted(g.owner),len(g.owner)//2))
    _,edges = g.crossing_matching(cut)
    selected = (edges[0],edges[len(edges)//2],edges[-1])
    tables = []
    for e in selected:
        exterior = {v:((x>>v)&1) if size==2 else choices[v-offset]
                    for v,size in g.exterior_domains(e)}
        tables.append(g.pair_energy(e,exterior))
    outside = None
    total = 0
    for states in product(range(6),repeat=len(selected)):
        local = 0
        for i,(v,p) in enumerate(selected):
            a,b = divmod(states[i],3)
            x = (x&~(1<<v))|(a<<v)
            choices[p-offset] = b
            local += tables[i][a][b]
        full = native.energy(x,choices)
        if outside is None:
            outside = full-local
        assert outside+local==full
        total+=1
    return total


def check_cut(g,left):
    t = len(g.bags)
    assert len(g.owner)<=3*len(left)<=2*len(g.owner)
    crossing,chosen = g.crossing_matching(left)
    assert 3*t<=169*crossing and crossing<=18*len(chosen)
    endpoints = {v for e in chosen for v in e}
    assert len(endpoints)==2*len(chosen)
    for a,b in chosen:
        assert (a in left)!=(b in left) and set(g.adj[a])&endpoints=={b} and set(g.adj[b])&endpoints=={a}
    pure = {i for i,bag in enumerate(g.bags) if bag<=left}
    mixed = {i for i,bag in enumerate(g.bags) if bag&left and i not in pure}
    right = set(range(t))-pure-mixed
    arcs = sum((u in pure)!=(v in pure) for f in g.banks[:4] for u,v in enumerate(f))
    between = sum((u in pure and v in right) or (v in pure and u in right)
                  for f in g.banks[:4] for u,v in enumerate(f))
    assert 9*min(len(pure),t-len(pure))<=20*arcs
    assert arcs<=8*len(mixed)+between and len(mixed)+between<=crossing
    return crossing,len(chosen)


def native_cuts():
    rng = Random(764822)
    result = []
    for side in (2,3,4):
        rows,n = square_order(side)
        g = NativeBags(rows,n)
        w = opposed_literal_word(rows,n)
        assert w is not None and all(any(((w>>(abs(v)-1))&1)==(v>0) for v in row) for row in rows)
        t = side**2
        assert all(len(bag)==958 for bag in g.bags)
        bank_edges = [(u,v) for f in g.banks[:4] for u,v in enumerate(f) if u!=v]
        assert Counter(bank_edges)==Counter(mgg_edges(side))
        assert g.spectral_cut_bound(range(4))==Fraction(3*t,169)
        assert g.spectral_cut_bound(range(4),gap=32) is None
        # Each realized nonloop guard arc has one distinct native binary--ternary contact.
        port = {c.binary:c for c in g.law.pairs.values()
                if c.binary in g.law.guards and any(k==1 and p==c.packet
                    for k,*_,p in g.law.adjacency[c.binary])}
        indexed = []
        for j,f in enumerate(g.banks[:4]):
            for i in range(t):
                h = j*2*t+2*i
                a,b = (3*n+15*k+5 for k in (h,h+1))
                p = port[a].packet
                assert g.owner[p]==g.cells.clauses[h] and (b,p) in g.law.pairs
                assert f[g.owner[p]]==g.owner[b]
                indexed.append((b,p))
        assert len(set(indexed))==4*t
        tests = []
        if t<=9:
            for mask in range(1<<t):
                if t<=3*mask.bit_count()<=2*t:
                    tests.append(check_cut(g,set().union(*(bag for i,bag in enumerate(g.bags) if mask>>i&1))))
        vertices = sorted(g.owner)
        for _ in range(20):
            tests.append(check_cut(g,set(rng.sample(vertices,len(vertices)//2))))
            selected = set().union(*rng.sample(g.bags,t//2))
            for v in rng.sample(vertices,6):
                selected.symmetric_difference_update((v,))
            tests.append(check_cut(g,selected))
        result.append((side,len(g.owner),len(tests),min(x for x,_ in tests),max(y for _,y in tests)))
    return result


def clean_frontier():
    result = []
    for t in (2,4,8,16):
        g = NativeBags(source_clauses(flat_paired_cover(2*t)),6*t)
        for a,b in g.edges:
            assert (g.owner[a]-g.owner[b])%t in {0,1,t-1}
        # In any partial cell only this cell and the preceding fully processed
        # right-side boundary bags can have edges across.
        order = sorted(g.owner,key=lambda v:(g.owner[v],v))
        rank = {v:i for i,v in enumerate(order)}
        delta = [0]*(len(order)+1)
        for a,b in g.edges:
            i,j = sorted((rank[a],rank[b]))
            delta[i]+=1
            delta[j]-=1
        cur=peak=0
        for d in delta:
            cur+=d
            peak=max(peak,cur)
        assert peak<=9*958
        result.append(peak)
    return result


def edited_occupancy():
    # The edit budget can be priced by the sum over alphabet-preserving coordinate shifts.
    words = list(product(range(2),range(3),range(2),range(3)))
    alphabet = (2,3,2,3)
    q = [Fraction(i+1,666) for i in range(len(words))]
    assert sum(q)==1
    edited = dict.fromkeys(words,Fraction(0))
    for u,p in zip(words,q,strict=True):
        v = min(w for w in words if sum(a!=b for a,b in zip(u,w,strict=True))<=1)
        edited[v]+=p
    for w in words:
        envelope = sum(p for u,p in zip(words,q,strict=True) if
                       sum((a-b)%k!=0 for a,b,k in zip(w,u,alphabet,strict=True))<=1)
        assert edited[w]<=envelope
    return len(words)


if __name__=="__main__":
    print("local shapes and actual pinned exteriors",pair_tables(),flush=True)
    print("complete original-state energies",actual_word_ratios(),flush=True)
    print("simultaneous three-edge conditional atoms",joint_native_exterior(),flush=True)
    print("all/split cut tests on square orders",native_cuts(),flush=True)
    print("clean prefix edge frontiers",clean_frontier(),flush=True)
    print("edited four-register laws",edited_occupancy(),flush=True)
