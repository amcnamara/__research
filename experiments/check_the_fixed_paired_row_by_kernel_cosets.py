"""Count ordered addresses by an independent-column section, grouping equal signatures."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb,prod

from check_one_row_of_a_paired_syndrome_with_a_known_lift import small


def mask(row):
    return sum(1<<i for i in row)


def eliminate(rows):
    """Greedily choose independent columns. Omit the dependent sites from representatives."""
    piv={}
    basis=[]
    free=[]
    for j in range(40):
        v=sum(1<<i for i,r in enumerate(rows) if j in r)
        assert v.bit_count()==3
        a=1<<j
        while v:
            low=v&-v
            if low not in piv:
                piv[low]=v,a
                free.append(j)
                break
            p,b=piv[low]
            v^=p
            a^=b
        if not v:
            basis.append(a)
    K=[0]
    for b in basis:
        K+=[x^b for x in K]
    assert all((mask(r)&x).bit_count()%2==0 for r in rows for x in K)
    return K,free


def cosets(rows,beta):
    K,free=eliminate(rows)
    shift=15|(beta<<6)
    assert len(rows)==40 and all(mask(r).bit_count()==3 for r in rows)
    assert shift not in K
    assert min(x.bit_count() for x in K if x&64)==12
    assert all(((shift^x)>>6)&1==beta for x in K if (shift^x).bit_count()<=10)
    tests=[mask(rows[i]) for i in (0,1,4,20)]
    assert all((shift&m).bit_count()%2==0 for m in tests)
    groups=defaultdict(list)
    for i in free:
        sig=tuple(m>>i&1 for m in K+[shift]+tests)
        groups[sig].append(i)
    factors=[[(mask(g[:r]),comb(len(g),r)) for r in range(1+len(g))]
             for g in groups.values()]
    counts,weights,hist=Counter(),Counter(),Counter()
    for sample in product(*factors):
        rep=sum(a for a,_ in sample)
        left=[v for v in K if (rep^v).bit_count()<=5]
        if not left:
            continue
        mass=prod(c for _,c in sample)
        counts['reached']+=mass
        weights['reached']+=mass*len(left)
        right=[u for u in K if (rep^shift^u).bit_count()<=5]
        if not right:
            continue
        hist[len(left),len(right)] += mass
        modes={(v^u^shift)&1 for u in right for v in left}
        for total,n in ((counts,mass),(weights,mass*len(left)*len(right))):
            total['all']+=n
            total['common']+=n*(len(modes)==2)
            for i,m in enumerate(tests):
                total[i]+=n*((rep&m).bit_count()%2)
    assert weights["reached"]==sum(comb(40,j) for j in range(6))==760099
    assert counts[0]==counts[1] and weights[0]==weights[1]
    assert counts[2]>counts[3] and weights[2]<weights[3]
    assert all(hist[u,v]==hist[v,u] for u,v in hist)
    assert len(free)+len(K).bit_length()-1==40
    return counts,weights,hist,K


def transpose(x,r,s):
    assert set(r).isdisjoint(s)
    for i,j in zip(r,s,strict=True):
        if (x>>i ^ x>>j)&1:
            x ^= (1<<i)|(1<<j)
    return x


def compare():
    expected = {
        (0,0):(48176,30038,65234,40214,0,0),
        (0,1):(12272,7158,15404,8948,0,0),
        (1,0):(198032,63552,301828,98074,8414,39852),
        (1,1):(53696,13890,80638,21902,5888,16940),
    }
    for yes,beta in product(range(2),repeat=2):
        rows=small(yes)
        c,w,hist,K=cosets(rows,beta)
        assert len(K)==4<<yes and c["reached"]==(667928,661792)[yes]
        assert max(k*l for k,l in hist)==(4,16)[yes]
        assert (c["all"],c[0],w["all"],w[0],c["common"],w["common"])==expected[yes,beta]
        # The second transposition keeps the public word but breaks the kernel.
        public=15|(beta<<6)
        assert transpose(public,rows[0],rows[1])==public
        assert transpose(public,rows[4],rows[20])==public
        assert all(transpose(v,rows[0],rows[1])==v for v in K)
        assert 3<<20 in K and transpose(3<<20,rows[4],rows[20]) not in K
        f=F(c[0],c["all"])
        assert (f+F(1,10)<F(9,20) if yes else f-F(1,10)>F(9,20))
        if yes:
            assert (f+F(1,10)>F(101,256))==(beta==0)
        print("alternative, mark, endpoint and word counts",yes,beta,expected[yes,beta])
        print("broken swap, distinct and weighted", c[2],c[3],w[2],w[3])


def margin():
    eta=F(649,1<<20)
    e=eta*1024/1027
    p=F(2,1027)
    assert e<F(1,1000)<p and p+e<F(1,8)
    assert F(21,64)*1024/1027>F(1,4)
    assert F(1,8)*F(7,8)<F(1,8)  # implies kappa > 1/2
    mode_zero=(1-F(3,4)**3)/2
    assert mode_zero==F(37,128)
    threshold,noise,tol=F(101,256),F(1,10),F(1,256)
    assert threshold-(mode_zero+noise+tol)==F(1,640)
    assert F(1,2)-noise-tol-threshold==F(1,640)
    # Sufficient finite conditions using H observations and entropy budget A.
    # A/H <= 2^-17 implies sqrt(A/(2H)) <= 1/512.
    # A/(minimum wrong-mode displacement) <= 2^-10 gives the other 1/512.
    assert F(1,512)**2==F(1,2**18) and 2*F(1,1024)+F(1,512)==tol
    print("one-sided margin at asymptotic tolerance",F(1,640))


if __name__=="__main__":
    compare()
    margin()
