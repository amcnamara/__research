"""Replay the two-control binary test proposed by the proof-cost audit."""
from check_overlapping_parity_triangles_with_one_fixed_crossing import locks,emit,observe,ordering,closure,value
from bisecting_the_residual_implications_of_hidden_parity_gates import up,forced,closure as paths,raw
from itertools import combinations

def simple(H,f,v):
    seed=up(H,f,v)
    if not seed:return True
    f,v=seed
    arcs=set()
    for m,b in H:
        if (v^b)&m&f or (m&~f).bit_count()!=2:
            continue
        x,y=[2*i+((b>>i)&1) for i in raw.bits(m&~f)]
        arcs.add((x,y^1))
        arcs.add((y,x^1))
    return forced(paths(arcs),0) is None

def two(n,H):
    assert not simple(H,0,0)
    assert not any(simple(H,i,0) and simple(H,i,i) for i in (1<<j for j in range(n)))
    for a,b in combinations(range(n),2):
        i,j=1<<a,1<<b
        if all(simple(H,i|j,x) for x in (0,i,j,i|j)):
            return a,b

def observed(m,r,sign,seed=165):
    base,B,H,F=locks(m,sign,r=r)
    n=base.n
    N,rows,labels,_=emit(n,F,2,seed)
    obs=observe(N,rows)
    G=ordering(closure(n,obs.H)[0])
    split=two(n,G)
    assert split==(None if sign else (5,42))
    from paying_for_one_hidden_site_on_a_long_forced_parity_path import greedy
    assert greedy(G,n,0,0) is None
    if sign:
        first=next(((j,b,g) for j in range(n) for b in (0,1)
                    if (g:=greedy(G,n,1<<j,b<<j)) is not None),None)
        if first:
            print("one greedy extension",first)
            x=obs.lift(first[2])
            assert not any(value(N,x,t) for t in rows)
        for a,b in combinations(range(n),2):
            i,j=1<<a,1<<b
            found=[(v,g) for v in (0,i,j,i|j) if (g:=greedy(G,n,i|j,v)) is not None]
            if found:
                v,g=found[0]
                x=obs.lift(g)
                assert not any(value(N,x,t) for t in rows)
                print("greedy extension",a,b,v,g)
                break
        else:
            raise AssertionError("no greedy extension")
    print('simple',m,r,sign,n,split, None if split is None else [labels.index(obs.variables[t]) for t in split])
    return split


if __name__=="__main__":
    for yes in (True,False):
        observed(9,12,yes)
