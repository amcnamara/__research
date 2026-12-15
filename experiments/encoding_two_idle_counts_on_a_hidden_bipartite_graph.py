"""Unit demands on both true shores. Colours only affect the idle options."""
from random import Random
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import encode,mix,mixed
from nonrooted_choices_on_faces_and_cubic_graphs import rows


def ring(h=2):
    return [(i,i,1) for i in range(h)]+[(i,(i+1)%h,0) for i in range(h)]


def listed(n,E):
    # The first three spares are shared. Private ones are indexed by colour.
    shared=[1<<(2*n+2+i) for i in range(3)]
    pool=[[],[]]
    o=2*n+5
    for c in (0,1):
        pool[c]=[1<<(o+j) for j in range(sum(b==c for u,v,b in E))]
        o+=len(pool[c])
    M=[shared+pool[c]+[(1<<i)|(1<<(n+1+j))
                      for i in [u,n] for j in [v,n]] for u,v,c in E]
    def demand(red):
        assert 0<=red<=n
        required=((1<<n)-1)*(1+(1<<(n+1)))
        for c,q in enumerate([n-red,red]):
            assert q<=len(pool[c])
            required|=sum(pool[c][q:])
        return required
    return M,demand


def fixture(h=2,pin=None,sign=0,seed=37):
    M,d=listed(h,ring(h))
    n,F=rows(M+[[0,d(0)^d(1)]],d(1))
    if pin is not None:
        F.append({1<<(n-1),0} if pin else {1<<(n-1)})
    H=mixed(n,F,seed)
    C,mark,P=encode(n,[f.copy() for f in H],sign,14,with_primary=True)
    return n,F,H,C,mark,P,mix(n,Random(seed))
