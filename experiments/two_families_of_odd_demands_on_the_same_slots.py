"""Mixed public tests for selecting the same k slots on two sides."""
from random import Random

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import encode,mixed,mix
from nonrooted_choices_on_faces_and_cubic_graphs import rows


def banks(t=3,extra=False):
    """Left labels 0..k-1 (also k if extra), right 0..k with k=2t-1."""
    assert t>=3
    def pair(a,b,i):
        return [a+i%(b-a),a+(i+1)%(b-a)]
    k=2*t-1
    return ([(pair(0,t,i),pair(t,k+1,i)) for i in range(t)]+
            [(pair(t,k+extra,i),pair(0,t,i)) for i in range(t)]+
            [(pair(t,k+extra,i),pair(t,k+1,i)) for i in range(2)])


def offered(t=3,extra=False):
    k=2*t-1
    r=k+extra
    spare=[1<<(r+k+1+j) for j in range(3)]
    M=[spare+[(1<<a)|(1<<(r+b)) for a in L for b in R] for L,R in banks(t,extra)]
    demand=((1<<k)-1)|(((1<<k)-1)<<r)|sum(spare)
    change=(1<<(r+t-1))|(1<<(r+k))
    return M,demand,change


def fixture(t=3,pin=None,sign=0,seed=37,extra=False):
    """Final primary z=0 requires all t special right labels. z=1 exchanges the last."""
    M,d,c=offered(t,extra)
    n,F=rows(M+[[0,c]],d)
    if pin is not None:
        F.append({1<<(n-1),0} if pin else {1<<(n-1)})
    H=mixed(n,F,seed)
    C,mark,P=encode(n,[f.copy() for f in H],sign,14,with_primary=True)
    return n,F,H,C,mark,P,mix(n,Random(seed))
