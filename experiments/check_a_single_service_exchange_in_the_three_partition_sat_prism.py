"""One variable successor permutation on an otherwise common host, with a common default."""
from collections import defaultdict
from dataclasses import replace
from random import Random
from types import SimpleNamespace
import networkx as nx

from check_three_positive_uses_at_two_unobserved_sat_names import folded
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from three_positive_uses_for_a_guarded_prism_marker import (
    default_word, literal, original_ground, three_use_marker, valid)
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    GuardedExactOne, ThreeFillShore, compile_exact_one_prism)


def successor_instance(source,compact):
    b = source.old.marker
    old = 1 if compact else default_word(source.old)
    old |= sum((1-literal(old,x)) << (y-1) for x,y in source.complement.items())
    rows = list(source.rows)
    j = next(i for i,row in enumerate(rows) if b in row)
    rows[0],rows[j] = rows[j],rows[0]
    copies = defaultdict(list)
    for i,row in enumerate(rows):
        # At default every position has a public value (1,0,0), independent of syntax.
        for k,name in enumerate(sorted(row,key=lambda x:(1-literal(old,x),x!=b))):
            assert literal(old,name)==(k==0)
            copies[name].append(1+9*i+3*k)
    nxt = {}
    for occ in copies.values():
        occ.sort(key=lambda z:((z-1)%9,z))
        nxt.update(zip(occ,occ[1:]+occ[:1],strict=True))
    m = source.m
    a,c = source.parts[:2]
    rows = a+c+tuple((nxt[z],z+1,z+2) for z in sorted(nxt))
    tap = 1 if compact else 4
    assert tap in copies[b]
    circuit = GuardedExactOne(9*m,rows,tap)
    assert len(set(map(frozenset,rows)))==9*m
    # One default positive word, using the first free tag order at every row.
    word = sum(0b100010001 << (9*i) for i in range(m))
    assert valid(circuit,word)
    job = compile_exact_one_prism(circuit)
    if compact:
        site,offset = job.probe
        job = replace(job,probe=(site,offset^1))
    return job,original_ground(compile_exact_one_prism(circuit),word)


def physical_frame(job):
    """Fixed scrambled signed indices at the existing bundle-to-Boolean interface."""
    n = 19*len(job.prism)
    rng = Random(2911)
    names = list(range(1,30*n+1))
    rng.shuffle(names)
    mapping = [v*(-1)**rng.getrandbits(1) for v in names]
    frame = SimpleNamespace(native=SimpleNamespace(mapping=mapping,sites=range(30*n)),
                            offsets=[rng.getrandbits(1) for _ in range(n)],
                            masks=[((1<<30)-1)<<(30*i) for i in range(n)])
    # One fixed sign choice per bundle, preserving all physical indices.
    for i in range(n):
        if physical_spin_check(frame,(i,),0)[1]:
            mapping[30*i] *= -1
    return frame


def physical_default(frame,g):
    result = {}
    for i in range(len(frame.masks)):
        sites,target = physical_spin_check(frame,(i,),(g>>i)&1)
        assert target == (g>>i)&1
        result.update((v,target if j==0 else 0) for j,v in enumerate(sites))
    return result


def run(compact):
    sources = [folded(no) if compact else three_use_marker(1,cnf,1)
               for no,cnf in enumerate((((1,-1),),((1,),(-1,))))]
    assert sources[0].m==sources[1].m
    m = sources[0].m
    before,after = (s.prism() for s in sources)
    prior = sum(r!=t for r,t in zip(before.checks,after.checks,strict=True))
    jobs = [successor_instance(s,compact) for s in sources]
    first,g = jobs[0]
    second,h = jobs[1]
    assert g==h and first.probe==second.probe
    frame = physical_frame(first)
    default = physical_default(frame,g)
    for no,(job,_) in enumerate(jobs):
        obs,(p,q) = job.physical(frame)
        assert default[p]==default[q]
        assert all(default[x]^default[y]==rhs for (x,y),rhs in obs)
        law = SimpleNamespace(ends=list(job.prism.edges()),n=len(job.prism))
        shore = g&((1<<law.n)-1)
        rows = [(j,(1<<x)^(1<<y),t) for j,(x,y,t) in enumerate(job.checks)]
        assert not ThreeFillShore(law,shore^((1<<law.n)-1),rows).count
        site,offset = job.probe
        masses = [ThreeFillShore(law,shore,rows+[(len(rows),1<<site,offset^b)]).count
                  for b in range(2)]
        unit = job.ground_factor<<m
        assert masses==[unit,(1-no)*(2 if compact else 4)*unit]
        print("m",m,"negative",no,"fixed named default",len(default),"counts",masses)
    a,p = first.physical(frame)
    b,q = second.physical(frame)
    assert p==q
    assert sorted(x for (x,_),_ in a)==sorted(x for (x,_),_ in b)
    assert [(y,t) for (_,y),t in a]==[(y,t) for (_,y),t in b]
    diff = [i for i,(l,r) in enumerate(zip(first.checks,second.checks,strict=True)) if l!=r]
    assert all(i in range(2+27*m,2+36*m,3) for i in diff)
    assert sum(l!=r for l,r in zip(a,b,strict=True))==30*len(diff)
    if compact:
        assert len(diff)==2
        i,j = diff
        assert [r[0][0] for r in a[30*i:30*i+30]]==[r[0][0] for r in b[30*j:30*j+30]]
    print("m",m,"prior changed checks",prior,"now",diff,"changed Boolean pairs",30*len(diff))


if __name__=="__main__":
    run(True)
    run(False)
