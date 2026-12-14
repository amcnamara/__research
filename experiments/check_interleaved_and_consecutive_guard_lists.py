"""Supplied orders, with a cross-component test in original coordinates."""
from combining_supplied_guard_orders_without_interleaving import (
    SimpleNamespace, basis, combine, layout, units)
from ordered_activities_from_guard_signatures import activities, bits, evaluate, moments
from interleaving_polar_components_with_crossing_affine_equations import pair, source
from charging_affine_tests_in_recovered_polar_pairs import answers, enlarged
from recovering_independent_polar_components_from_mixed_rows import (
    best, group, local_rows, split)
from repairing_private_pairs_on_a_common_quadratic_space import mixed, linear_chart
from testing_affine_identities_when_the_mixed_polar_has_rank_two import mix
from random import Random


def width(w,t,inter):
    def pos(i,j):
        return i+t*j if inter else 12*i+j
    rows=[None]*(12*t)
    for i in range(t):
        for j,(m,b) in enumerate(w.flags):
            rows[pos(i,j)]=(sum(1<<pos(i,h) for h in bits(m)),b)
    # Normals of the four charged positions in each original pair.
    assert [w.chart.flags[j] for j in (0,1,3,4)]==[4096,2048,64,32]
    v=sum(1<<pos(i,j) for i in range(t) for j in (0,1,3,4))
    log=[]
    got=activities(rows,[(v,0)],0,10000,log)
    if got is not None:
        assert set(got)=={0,1}
        if inter:
            assert log[5*t-1][0]==9**t
        return max(a for a,b in log)


def check_orders():
    w=best(12,pair(0),4)
    assert not w.tests
    for t,expected in zip((1,2,3,4,6),(10,90,810,7290,None)):
        packed,spread=width(w,t,False),width(w,t,True)
        assert spread==expected and packed==(10 if t==1 else 18)
        print('keys',t,spread,packed,flush=True)
    p=activities(w.flags,[(27,0)])
    assert list(map(len,(p[0],p[1])))==[31,30]
    for k in (0,1):
        assert len(basis(moments(12,x) for x in p[k]))==len(p[k])


def dimension(n,X):
    return len(basis(moments(n,x) for x in X))


def charts(n,H):
    # The comparison grants each of these recovered groups and charts.
    return [(U,best(n,local_rows(n,H,U),4)) for U in group(n,H,split(n,H),4,[])]


def crossed(outside):
    n,F=source(2)
    X=answers(12,pair(0))
    direct=[x|(y<<12) for x in X for y in X if ((x^y)&3120).bit_count()%2]
    assert len(direct)==4704
    filters=[{0,16|(16<<12)}]
    if outside:
        # Fix p=1+a_0+f_3 and leave u,v free. A second test needs u=v=1.
        p,u,v=1<<24,1<<25,1<<26
        n+=3
        F.append({0,p,1,1<<23})
        direct=[x|(p*(1^(x&1)^(x>>23)))|y for x in direct for y in (0,u,v,u|v)]
        filters.extend([{0,u|v},{0,p|u,p|v,16|(16<<12)}])
    H=mixed(n,F,37)
    A=charts(n,H)
    log=[]
    L=combine(n,H,A,128,log)
    assert L is not None and combine(n,H,A[:1]) is None
    assert combine(n,H+[{0}],A)==[]
    # Convert every retained word back for an independent rank comparison.
    G=mix(n,Random(37))
    Y=[sum(((((h>>1)&x).bit_count()^h)&1)<<i for i,h in enumerate(G)) for x in L]
    assert set(Y)<=set(direct) and dimension(n,direct)==dimension(n,Y)==len(Y)
    hit=[]
    for g,f in zip(linear_chart(n,filters,37),filters):
        assert [evaluate(g,x) for x in L]==[evaluate(f,y) for y in Y]
        counts=[sum(not evaluate(f,y) for y in Z) for Z in (direct,Y)]
        assert all(counts)
        hit.append(counts)
    assert hit[0][0]==720*(4 if outside else 1)
    print('cross',n,len(direct),len(Y),hit,max(a for a,b in log),flush=True)


def recovered(t):
    n,F=enlarged(t,2)
    H=mixed(n,F,37)
    A=charts(n,H)
    w=layout(n,H,A)
    assert len(w.tests)==2
    log=[]
    X=combine(n,H,A,128,log)
    g=linear_chart(n,[{0,16|(16<<12)}],37)[0]
    Y=[x for x in X if not evaluate(g,x)]
    assert Y
    print('recovered',n,len(A),len(X),len(Y),max(a for a,b in log),Y[0],flush=True)


def growing(h):
    # One enlarged local support per pair. Each new pivot reads just a_0.
    n=24+2*h
    F=source(2)[1]
    W=best(12,pair(0),4)
    assert all(not (g&1) for g in W.chart.flags)
    C=[]
    for i in range(2):
        U=[1<<(12*i+j) for j in range(12)]
        Z=[1<<(24+h*i+j) for j in range(h)]
        F.extend({z|U[0]} for z in Z)
        extra=[x for x in units(n) if x not in U+Z]
        flag=tuple(2*x for x in extra+Z)+tuple(g<<(12*i) for g in W.chart.flags)
        a=list(flag).index(2*U[0])
        rows=[(0,1)]*len(extra)+[(1<<a,1)]*h+[(m<<(n-12),b) for m,b in W.flags]
        w=SimpleNamespace(chart=SimpleNamespace(flags=flag),flags=rows,tests=[])
        C.append((U+Z,w))
    L=layout(n,F,C)
    assert L is not None
    log=[]
    assert activities(L.flags,L.tests,0,36,log)
    print('long',h,n,max(a for a,b in log),flush=True)


if __name__=='__main__':
    check_orders()
    for i in range(2):
        crossed(i)
        recovered(2+i)
    for h in (4,16,48):
        growing(h)
