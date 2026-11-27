"""Conditional matching counts by binary planes and by seeded alternating-cycle charts."""

from collections import Counter
from fractions import Fraction
from itertools import product, permutations

from conditioning_dimer_face_parities import count_evidence, expanded_control, geometry, insert, trace
from face_score_rank import edge, matchings, neighbors, prism
from grouped_tree_selection import insert as add_word
from polyhedral_dimer_completion import HEPT, REPORT


def eliminate(basis, mask):
    for leading in sorted(basis, reverse=True):
        if mask >> (leading-1) & 1:
            mask ^= basis[leading]
    return mask


def null_basis(equations, width):
    pivots = {}
    for row in equations:
        add_word(pivots,row)
    out = []
    for j in range(width):
        if j+1 in pivots:
            continue
        word=1<<j
        for p in sorted(pivots):
            if (pivots[p]&word).bit_count()%2:
                word ^= 1<<(p-1)
        out.append(word)
    return out


def plane_model(faces, pins, seed):
    sites,dual=geometry(faces)
    edges=list(dual)
    coord={e:1<<j for j,e in enumerate(edges)}
    eq=[sum(coord[e] for e in edges if v in e) for v in sites]
    eq += [sum(coord[e] for e in edges if f in dual[e]) for f in pins]
    directions=null_basis(eq,len(edges))
    forms={e:sum(1<<j for j,v in enumerate(directions) if v & coord[e]) for e in edges}
    products=set()
    for v in sites:
        a,b=sorted(forms[e] for e in edges if v in e and e not in seed)
        if a and b:
            products.add((a,b))
    return len(directions),forms,sorted(products)


def greedy_planes(products):
    span={}
    count=0
    for a,b in products:
        if all(eliminate(span,v) for v in (a,b,a^b)):
            add_word(span,a)
            add_word(span,b)
            count+=1
    return count,span


def transversal(products,limit):
    planes=sorted({tuple(sorted([a,b,a^b])) for a,b in products if a!=b})
    def rec(basis,selected):
        left=[row for row in planes if all(eliminate(basis,x) for x in row)]
        if not left:
            return tuple(selected)
        if len(selected)>=limit:
            return None
        freq=Counter(x for row in left for x in row)
        for x in sorted(left[0],key=lambda y:-freq[y]):
            new=basis.copy()
            add_word(new,x)
            w=rec(new,selected+[x])
            if w is not None:
                return w
        return None
    return rec({},[])


def affine_count(equations, dimension):
    piv={}
    for word,rhs in equations:
        while word:
            p=word.bit_length()
            if p not in piv:
                piv[p]=word,rhs
                break
            a,b=piv[p]
            word ^= a
            rhs ^= b
        else:
            if rhs:
                return 0
    return 1<<(dimension-len(piv))


def estimator(products, T, dimension, report):
    """Exact counts when the reporter is a linear increment from its seed bit."""
    root={}
    for j,t in enumerate(T):
        word,label=t,1<<j
        while word.bit_length() in root:
            v,h=root[word.bit_length()]
            word ^= v
            label ^= h
        root[word.bit_length()]=word,label

    def coefficients(x):
        label=0
        while x and x.bit_length() in root:
            v,h=root[x.bit_length()]
            x ^= v
            label ^= h
        return None if x else label
    terms=[]
    fixed=[]
    for a,b in products:
        if a==b:
            fixed.append((a,0))
            continue
        for typ,chosen in enumerate((a,b,a^b)):
            code=coefficients(chosen)
            if code is not None:
                terms.append((typ,code,a,b))
                break
        else:
            raise ValueError("transversal misses a plane")
    result=[0,0]
    for w in range(1<<len(T)):
        eq=fixed+[(a,(w>>j)&1) for j,a in enumerate(T)]
        for typ,code,a,b in terms:
            bit=(w&code).bit_count()&1
            if typ<2 and bit:
                eq.append((b if typ==0 else a,0))
            if typ==2 and not bit:
                eq.append((a,0))
        for value in range(2):
            result[value]+=affine_count(eq+[(report,value)],dimension)
    return result


def insert_and_lift(faces,pins,m,at,port_map,piece,cap,private,offset):
    nf,where,aliases=insert(faces,at,port_map,piece,cap)
    np=dict(pins)
    for f in offset:
        if where[f] in np:
            np[where[f]] ^= 1
    for f,t in private.items():
        np[where[f]]=t
    mv={aliases.get(e,e) for e in m}
    original,_=geometry(faces)
    current,dual=geometry(nf)
    newly=current-original
    occupied={v for e in mv for v in e}
    free=newly-occupied
    local=neighbors([e for e in dual if free.issuperset(e)],free)
    fillings=[w for w in matchings(local,free)
              if all(sum(where[f] in dual[e] for e in w)%2==target for f,target in private.items())]
    assert len(fillings)==1
    return nf,np,mv|fillings[0],where,aliases


def prism_control(L,lift):
    n=2*L
    faces=prism(n)
    pins={2+j:0 for j in range(0,n,2)}
    seed={edge(i,n+i) for i in range(n)}
    query=edge(1,2)
    dimension,forms,products=plane_model(faces,pins,seed)
    T=transversal(products,1)
    assert dimension==L+1 and T is not None and len(T)==1
    assert estimator(products,T,dimension,forms[query])==[1<<L,1]
    if not lift:
        return
    sites,dual=geometry(faces)
    adj=neighbors(dual,sites)
    assert trace(faces)[2]==2
    at=0
    for ports in permutations((1,n-1,n)):
        pm=dict(zip(ports,(1,6,7)))
        nf,_,_=insert(faces,at,pm,HEPT,0)
        if trace(nf)[2]==1:
            break
    else:
        raise AssertionError("no heptagonal merge")
    faces,pins,seed,where,aliases=insert_and_lift(faces,pins,seed,at,pm,HEPT,0,{3:1,4:0,5:0,6:0},(0,2))
    query=aliases.get(query,query)
    u,v=query
    sites,dual=geometry(faces)
    other=sorted(neighbors(dual,sites)[u]-{v})
    faces,pins,seed,where,_=insert_and_lift(faces,pins,seed,u,{v:3,**dict(zip(other,(6,8)))},
                                            REPORT,9,{0:0,2:1,6:0,8:1},(4,))
    assert trace(faces)[2]==1 and len(faces[where[1]])==5
    dimension,forms,products=plane_model(faces,pins,seed)
    lower,_=greedy_planes(products)
    for k in range(lower,10):
        T=transversal(products,k)
        if T is not None:break
    assert T is not None
    report=0
    boundary=faces[where[1]]
    for a,b in zip(boundary,boundary[1:]+boundary[:1]):
        report ^= forms[edge(a,b)]
    result=estimator(products,T,dimension,report)
    assert result==[1<<L,1]
    assert count_evidence(faces,pins)==sum(result)
    return len(T),result


def heat_bath_control():
    faces=prism(6)
    sites,dual=geometry(faces)
    states=list(matchings(neighbors(dual,sites),sites))
    def valid(m):
        return all(sum(i in dual[e] for e in m)%2==0 for i in (2,4,6))
    allowed=[s for s in states if valid(s)]
    assert len(states)==20 and len(allowed)==9
    transition=Counter()
    positive_hosts=0
    seed=frozenset(edge(i,i+6) for i in range(6))
    for x in allowed:
        for y in states:
            left=set(x^y)
            cycles=[]
            while left:
                first=next(iter(left))
                group={first}
                queue=[first]
                while queue:
                    e=queue.pop()
                    neighbors_in_difference={f for f in left if set(e)&set(f)}
                    left-=neighbors_in_difference
                    queue+=list(neighbors_in_difference-group)
                    group|=neighbors_in_difference
                cycles.append(group)
            candidates=[]
            for bits in product(range(2),repeat=len(cycles)):
                trial=set(x)
                for inside,c in zip(bits,cycles):
                    if inside:trial ^= c
                if valid(trial):candidates.append(frozenset(trial))
            if x==seed:
                positive_hosts+=int(any((1,2) in s for s in candidates))
            for z in candidates:
                transition[x,z]+=Fraction(1,len(states)*len(candidates))
    for x in allowed:
        assert sum(transition[x,y] for y in allowed)==1
        assert all(transition[x,y]==transition[y,x] for y in allowed)
    assert positive_hosts==1 and Fraction(positive_hosts,len(states)) <= Fraction(1,8)
    return positive_hosts,len(states)


def mixed_square_control():
    for rotation in range(4):
        bad={}
        for h,v in product(range(2),repeat=2):
            ports=[h,v,h,v]
            ports=ports[rotation:]+ports[:rotation]
            x,y=ports[:2]
            edges=[0,1^y,x^y,1^x]
            assert sum(edges)%2==0
            degrees=[ports[i]+edges[i]+edges[i-1] for i in range(4)]
            invalid=[i for i,u in enumerate(degrees) if u!=1]
            if h==v:
                assert not invalid
            else:
                assert len(invalid)==1 and degrees[invalid[0]]==3
                bad[h,v]=invalid[0]
        assert bad[0,1]!=bad[1,0]


if __name__=='__main__':
    mixed_square_control()
    h,total=heat_bath_control()
    print(f'Exact reversible overlay transition matrix; {h}/{total} hosts contain every required prism cycle.')
    for L in (3,5,13,37):
        prism_control(L,False)
    for L in (3,5):
        t,answers=prism_control(L,True)
        print(f'Single-strand prism with {2*L} columns: plane transversal {t}, pentagon split {answers}.')
    faces,pins,k=expanded_control()
    all_match=[]
    assert count_evidence(faces,pins,all_match)==3
    d,_,products=plane_model(faces,pins,all_match[0])
    p,span=greedy_planes(products)
    print(f'150-site compiled exact-cover control: residual dimension {d}, {len(products)} nontrivial products, disjoint plane packing {p}, transversal upper bound {len(span)}.')
