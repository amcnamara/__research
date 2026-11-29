"""Four relative orientations, exact matching pessimists and both wide physical printers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from cubic_witnesses_in_unbounded_signed_cut_cliques import (
    CliqueSplit, clean_triples, collision_events, conditional_pairing, construct_sparse,
    balanced_pairs, fix_square, rounded_block, sparse_printed_word,
)
from gaussian_witnesses_on_signed_ordinary_triples import loss
from signed_cut_or_clique_forest_on_ordinary_triples import construct, cut_decomposition, signed_graph


def xor_blocks(b):
    assert b>=3 and (b & (b+1))==0
    return [(u,v,u^v) for u in range(1,b+1) for v in range(u+1,b+1) if v < (u^v) <= b]


def matchings(vertices):
    if not vertices:
        yield []
        return
    a=vertices[0]
    for i,b in enumerate(vertices[1:],1):
        for rest in matchings(vertices[1:i]+vertices[i+1:]):
            yield [(a,b)]+rest


def isolated(rows,pairs):
    group={v:i for i,pair in enumerate(pairs) for v in pair}
    mapping=[tuple(sorted(group[v] for v in r)) for r in rows]
    frequency=Counter(mapping)
    return sum(len(set(x))==3 and frequency[x]==1 for x in mapping)


def pessimism(rows,pairs):
    fixed={v:u for a,b in pairs for v,u in ((a,b),(b,a))}
    return len(rows)-sum(c*matching_probability(e,fixed,0) for e,c in collision_events(rows))


def matching_probability(edges, fixed, remaining):
    denominator=1
    for u,v in edges:
        if u in fixed or v in fixed:
            if fixed.get(u)!=v:
                return Fraction(0)
        else:
            denominator*=remaining-1
            remaining-=2
    return Fraction(1,denominator)


def pairing_controls():
    tests=0
    for sites,rows in [(list(range(1,8)),xor_blocks(7)),
                       (list(range(1,10)),[(1,2,3),(1,4,5),(2,6,9),(4,6,7),(3,5,8)]),
                       (list(range(1,9)),[(1,3,5),(2,4,6),(1,2,8),(5,6,7)])]:
        all_sites=sites+[0] if len(sites)%2 else sites
        mean=sum(c*matching_probability(e,{},len(all_sites)) for e,c in collision_events(rows))
        total=0
        for pairs in matchings(all_sites):
            bound=pessimism(rows,pairs)
            assert bound<=isolated(rows,pairs)
            total+=bound
            tests+=1
        count=1
        for odd in range(1,len(all_sites),2):
            count*=odd
        assert Fraction(total,count)==len(rows)-mean
        paired=conditional_pairing(sites,rows)
        assert pessimism(rows,paired)>=len(rows)-mean
    return tests


def signed_split(seed):
    rng=Random(seed)
    base=xor_blocks(7)
    a,b,c=base.pop(0)
    # Extra crossing paths to the marked old site are pendant. Internal duplicate
    # paths must instead be marked. Different signs in their scopes can cancel cubics.
    rows=base+[(a,b,100),(a,c,100),(b,c,100)]+[base[0],base[1]]
    rows+=[(100,101,102),(1,50,51),(51,52,53),(1,54,55),(5,58,59)]
    gaug={v:rng.choice((-1,1)) for r in rows for v in r}
    switched=[]
    for i,r in enumerate(rows):
        flip=rng.choice((-1,1))
        signed=tuple(v*gaug[v]*flip for v in r)
        if i in (9,10):
            signed=(-signed[0],signed[1],signed[2])
        switched.append(signed)
    graph,p=signed_graph(switched)
    block=set(range(1,8))
    marked={100}|{h for h in graph if h<0 and set(graph[h])<=block}
    split=CliqueSplit(graph,marked,block)
    return switched,graph,p,marked,split


def folded_checks():
    tested=0
    for seed in range(24):
        rows,g,p,marked,split=signed_split(seed)
        assert len(marked)==7 and split.pendant==3 and split.components==7
        for j in (None,0,1,3):
            pairs=balanced_pairs(split.block,j)
            bindings=split.bindings(pairs)
            polynomial=split.odd_polynomial(rows,bindings)
            norm=sum(c*c for c in polynomial.values())
            measured=0
            for bits in product((0,1),repeat=len(pairs)):
                costs=[literal_score(rows,w) for w in split.words(bindings,bits)]
                a=sum(c*(-1)**sum(bits[i] for i in mask) for mask,c in polynomial.items())
                assert a==2*(costs[0]-costs[1]-costs[2]+costs[3])
                measured+=a*a
                assert 16*min(costs)<=2*len(rows)-(len(g)-p)+p+1+split.components-split.pendant-2*abs(a)
                tested+=1
            assert measured==norm*(1<<len(pairs))
            bits,actual=fix_square(polynomial,len(pairs))
            assert actual*actual>=norm
            rounded=rounded_block(rows,split,pairs,0,marked)
            assert rounded.odd_square==norm and rounded.failures==loss(rows,rounded.raw)
    return tested


def planted_wide(b,rng):
    core=xor_blocks(b)
    assert len(core)==b*(b-1)//6
    mono=(b-1)*(b-3)//24
    wanted=32*(mono//2)//3
    private=wanted-len(core)
    assert private>=0
    scopes=core+[(1,b+2*i+1,b+2*i+2) for i in range(private)]
    g,_=signed_graph(scopes)
    cut,marked,_=cut_decomposition(g)
    assert not marked
    monorows=[i for i,r in enumerate(scopes) if len({cut[v] for v in r})==1]
    assert len(monorows)==mono
    for shift in range(32):
        plant={v:rng.randrange(2) for v in g}
        if sum(len({plant[v] for v in scopes[i]})==1 for i in monorows)<=mono//2:
            break
    else:
        raise AssertionError("finite fixture generator failed")
    forced,flexible={},[]
    for i in monorows:
        r=scopes[i]
        if len({plant[v] for v in r})==1:
            forced[i]=plant[r[0]]
        else:
            flexible.append(i)
    lost=sum(pos!=cut[scopes[i][0]] for i,pos in forced.items())
    extra=mono//2-lost
    assert 0<=extra<=len(flexible)
    for j,i in enumerate(flexible):
        forced[i]=cut[scopes[i][0]]^(j<extra)
    rows=[]
    for i,r in enumerate(scopes):
        pos=forced[i] if i in forced else int(any(plant[v] for v in r))
        rows.append(tuple(v if pos else -v for v in r))
    assert loss(rows,plant)==0
    assert 32*loss(rows,cut)>=3*len(rows) and 32*loss(rows,{v:1-a for v,a in cut.items()})>=3*len(rows)
    return tuple(rows),g,marked


def native_controls(rng):
    words=native=0
    stats=[]
    for b in (31,63):
        rows,g,marked=planted_wide(b,rng)
        model=construct_sparse(rows)
        assert model.mode=='cubic' and model.block_size==b and 32*loss(rows,model.raw)<3*len(rows)
        if b==63:
            previous=construct(rows)
            assert previous.mode=='width limit' and previous.width==63
        for decorated in (False,True):
            physical=[r for packet in print_native(rows,decorated)[2] for r in packet]
            random_print,_=transformed(physical,rng)
            x,result=sparse_printed_word(random_print)
            assert literal_score(random_print,x)==result.failures
            assert 32*result.failures<3*len(rows)
            native+=len(random_print)
            words+=1
        # Exactly square-maximizing swaps can also be checked without a lucky word or a witness.
        split=CliqueSplit(g,marked,set(range(1,b+1)))
        pairs=balanced_pairs(split.block,41)
        direct=rounded_block(rows,split,pairs,model.parameter,marked)
        terms=split.odd_polynomial(rows,split.bindings(pairs))
        cubic=sum(value*value for mask,value in terms.items() if len(mask)==3)
        assert direct.odd_square>=cubic>=Fraction(b*b,32)
        stats.append((b,len(rows),len(g),model.parameter,model.failures,model.odd_square,direct.odd_square,cubic))
    corners=[tuple(v*s for v,s in zip((1,2,3),signs)) for signs in product((-1,1),repeat=3)]
    no=construct_sparse(corners)
    assert no.mode=='exact' and no.failures==1
    return stats,words,native


def marked_crossings(rng):
    """An attachment with enough repeated crossing pairs to pay for the whole deficit."""
    b,z=31,1000
    core=xor_blocks(b)
    removed=[row for row in core if 1 in row][:6]
    kept=[row for row in core if row not in removed]
    scopes=kept+[(u,v,z) for row in removed for u,v in combinations(row,2)]
    scopes += [kept[0],(z,z+1,z+2)]+[(1,40+2*j,41+2*j) for j in range(43)]
    rows=[]
    for row in scopes:
        common=rng.choice((-1,1))
        rows.append(tuple(v*common*(rng.choice((-1,1)) if v==z else 1) for v in row))
    graph,p=signed_graph(rows)
    block=set(range(1,b+1))
    marked={z}|{v for v in graph if v<0 and set(graph[v])<=block}
    split=CliqueSplit(graph,marked,block)
    required=Fraction(len(rows),2)+p-(len(graph)-p)+1+split.components
    assert (len(marked),split.components,split.pendant,required)==(4,4,23,17)
    losses=[]
    for j in range(8):
        pairs=balanced_pairs(block,j)
        bindings=split.bindings(pairs)
        for _ in range(32):
            bits=[rng.randrange(2) for pair in pairs]
            best=min(literal_score(rows,w) for w in split.words(bindings,bits))
            assert 32*best<3*len(rows)
            losses.append(best)
    return len(rows),len(losses),max(losses),split.pendant,required


def transitive_cubic_control():
    """Every balanced core word has unary score of magnitude one."""
    b=63
    core=xor_blocks(b)
    remaining=set(core)
    orbits=[]
    while remaining:
        row=min(remaining)
        orbit=[]
        while row in remaining:
            orbit.append(row)
            remaining.remove(row)
            row=tuple(sorted((v<<1)^(0x43 if v&32 else 0) for v in row))
        assert row==orbit[0]
        orbits.append(orbit)
    assert [len(o) for o in orbits]==[63]*10+[21]
    poles={row:(1 if i in (1,2,3,4,5,10) else -1) for i,o in enumerate(orbits) for row in o}
    unary=Counter()
    for row,sign in poles.items():
        for u in row:
            unary[u]+=sign
    assert set(unary.values())=={1}
    rows=[tuple(poles[r]*v for v in r) for r in core]
    rows += [(1,b+2*i+1,b+2*i+2) for i in range(810-len(rows))]
    g,p=signed_graph(rows)
    cut,marked,_=cut_decomposition(g)
    base=sorted((loss(rows,cut),loss(rows,{v:1-b for v,b in cut.items()})))
    assert not p and not marked and min(base)*32>=3*len(rows)
    split=CliqueSplit(g,marked,set(range(1,b+1)))
    pairs=balanced_pairs(split.block,41)
    terms=split.odd_polynomial(rows,split.bindings(pairs))
    cubic=sum(v*v for m,v in terms.items() if len(m)==3)
    trial=rounded_block(rows,split,pairs,0,marked)
    assert cubic>=Fraction(b*b,32) and trial.failures*32<3*len(rows)
    return len(rows),base,cubic,trial.failures


def large_regime_control():
    """Exercise a clique beyond the proved large-block threshold on actual old rows."""
    b=511
    scopes=xor_blocks(b)
    old={v:v%2 for v in range(1,b+1)}
    plant={v:(v>>1)%2 for v in old}
    mono=(b-1)*(b-3)//24
    remaining=mono//2
    core=[]
    for row in scopes:
        old_mono=all(old[v]==0 for v in row)
        has_planted_one=any(plant[v] for v in row)
        positive=has_planted_one and (not old_mono or remaining>0)
        if old_mono and positive:
            remaining-=1
        core.append(tuple(v if positive else -v for v in row))
    assert not remaining
    size=32*(mono//2)//3
    petals=[(1,b+2*j+1,b+2*j+2) for j in range(size-len(core))]
    rows=core+petals
    def extend(word):
        return word|{vertex:bit for _,u,v in petals for vertex,bit in ((u,0),(v,1))}
    baseline=extend(old)
    base=sorted((loss(rows,baseline),loss(rows,{v:1-a for v,a in baseline.items()})))
    assert base==[mono//2,mono-mono//2] and 32*base[0]>=3*size
    assert loss(rows,extend(plant))==0
    n=len(baseline)
    k=max(0,2*size-16*((3*size-1)//32)-7-n)
    assert b>=16*(k+9)
    g,p=signed_graph(core)
    assert not p
    split=CliqueSplit(g,set(),set(old))
    pairs=balanced_pairs(split.block,511)
    bindings=split.bindings(pairs)
    polynomial=split.odd_polynomial(core,bindings)
    cubic=sum(a*a for m,a in polynomial.items() if len(m)==3)
    isolated_count=isolated(scopes,pairs)
    assert 32*isolated_count>=b*b and cubic>=isolated_count
    bits,odd=fix_square(polynomial,len(pairs))
    best=min(loss(rows,extend(word)) for word in split.words(bindings,bits))
    assert 2*abs(odd)>k+9 and best*32<3*size
    return b,n,size,k,base,isolated_count,cubic,best


def counting_bounds():
    count=0
    for k,r in product(range(33),range(25)):
        K=k+r+9
        for b in (16*K,16*K+1,19*K,32*K):
            minimum=Fraction(b*(b-1)-b*r-K,6)-2*r
            assert 8*minimum>=b*b
            # The union bound on transversal triples of a partial Steiner system.
            bad=Fraction(3,b-1)+Fraction(3,b-3)+Fraction(b,(b-3)*(b-5))
            assert bad<=Fraction(1,2)
            unique=Fraction(b*b,16)-2*r
            assert 32*unique>=b*b and 4*unique>K*K
            count+=1
    return count


if __name__=='__main__':
    print('Complete matching pessimists',pairing_controls(),flush=True)
    print('Four-orientation literal controls',folded_checks(),flush=True)
    print('Large-clique counting inequalities',counting_bounds(),flush=True)
    print('Leaf-paid four-way completions',marked_crossings(Random(93811)),flush=True)
    print('Unit unary score on the balanced core',transitive_cubic_control(),flush=True)
    print('Old width failure, recovered words and microscopic scores',native_controls(Random(630127)),flush=True)
    print('Wide-regime planted old source',large_regime_control(),flush=True)
