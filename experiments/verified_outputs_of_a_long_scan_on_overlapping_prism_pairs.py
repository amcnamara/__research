"""Born draws and direct named SAT completion, with no target input.

The signed cycle enters through unordered recovered data pairs. The
quantum law uses a polynomial classical contraction of the work arcs.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import pi, sqrt
from random import Random

import numpy as np

from long_heat_bath_power_on_a_frustrated_signed_cycle import direct, steps
from writing_a_public_sat_word_after_a_local_walk_rejection import (
    SignedFourChecks, _physical_word, literal_score, ordinary_rows, print_native,
    odd_target, transformed, near_square_sample, optimal_word,
    recover_printed_junctions, parity, HOT
)


def coeffs(n,d,t):
    k = np.arange(d+1)
    z = 1-k/(2*n)
    a,b = np.ones_like(z),np.zeros_like(z)
    for _ in range(t):
        a,b = -b,a+2*z*b
    return np.array([a+b,a-b])


def draw(bits,n,t,rng,*,verify=None):
    """Choose the specific arc category and then its site from the joint law.

    w_i(b) records which Fourier term of the signed edge at i was used.
    The character of site i is the change between b_{i-1} and b_i.
    Suffix Gram arrays below sum out the unmeasured site bits.
    """
    d = len(bits)
    shift = rng.randrange(d)
    # The unused-site flip, if selected, is attached to the final site.
    # A rotation followed by a bit translation preserves the signed cycle.
    signs = bits[shift:]+bits[:shift]
    z = np.exp(1j*pi/4)
    w = np.array([[(1+z)/2, (1-z)/2*(1-2*h)] for h in signs])
    tab = coeffs(n,d,t)
    ind = np.arange(4)
    def suffix(flip):
        # State 2*r+u records the initial and latest edge labels.
        tail = [None]*(d+1)
        for i in reversed(range(d)):
            a = np.zeros((4,4,i+1,i+1),complex)
            for s in range(2):
                nxt = ind^s
                c = w[i,nxt%2]
                if i==d-1:
                    v = c[:,None]*(nxt//2==nxt%2)[:,None]*tab[s*flip,s:s+i+1]
                    a += np.einsum('id,je->ijde',v,v.conj())
                else:
                    q = tail[i+1][nxt[:,None],nxt[None,:],s:s+i+1,s:s+i+1]
                    a += np.einsum('i,j,ijde->ijde',c,c.conj(),q)
            tail[i]=a
        return tail
    def mass(tail,i,v):
        if i==d:
            return abs(v)**2
        r = np.einsum('id,je,ijde->',v,v.conj(),tail[i])
        assert abs(r.imag)<1e-10 and r.real>=-1e-12
        return max(0.,r.real)
    def advance(i,v,x,flip):
        a = np.zeros((4,i+2),complex)
        for s in range(2):
            a[:,s:s+i+1] += w[i,ind%2,None]*v[ind^s,:]*(-1)**(x*s)/sqrt(2)
        if i<d-1:
            return a
        if not flip:
            return (a[0]+a[3])@tab[0]
        total=0j
        for s in range(2):
            c = w[i,ind%2]*(ind//2==ind%2)
            total += (c@v[ind^s,:])@tab[s,s:s+i+1]*(-1)**(x*s)/sqrt(2)
        return total

    start=np.array([[1.],[0.],[0.],[1.]])
    tail=suffix(0)
    p0=(1-d/(4*n))*mass(tail,0,start)
    assert 0<=p0<=1
    flip=int(rng.random()>=p0)
    if flip:
        del tail
        tail=suffix(1)
        assert abs(p0+d/(4*n)*mass(tail,0,start)-1)<1e-10
    v=start
    answer=[]
    for i in range(d):
        both=[advance(i,v,x,flip) for x in range(2)]
        p=[mass(tail,i+1,u) for u in both]
        assert abs(sum(p)-mass(tail,i,v))<1e-10
        x=int(rng.random()*sum(p)>=p[0])
        v=both[x]/sqrt(p[x])
        answer.append(x)
    if verify is not None:
        def walk(i,v,code):
            if i==d:
                verify[code]+=abs(v)**2*(1/(4*n) if flip else (1-d/(4*n))/d)
                return
            for x in (0,1):
                walk(i+1,advance(i,v,x,flip),code|(x<<((shift+i)%d)))
        walk(0,start,0)
    return answer[-shift:]+answer[:-shift],flip,p0


def check_small():
    class Fixed(Random):
        def __init__(self,r,flip):
            super().__init__(991)
            self.shift=r
            self.force=flip
        def randrange(self,d):
            return self.shift
        def random(self):
            if self.force is None:
                return super().random()
            a = self.force
            self.force=None
            return .999999999 if a else 0.
    for d in (6,8):
        n = 2*d+3
        t = steps(d,n)
        probs,_ = direct(d,n,t)
        check = np.zeros_like(probs)
        for r in range(d):
            for flip in (0,1):
                # In direct(), the low endpoint of the distinguished edge
                # is site d-1 and its high endpoint is site zero.
                _,chosen,_ = draw([0]*(d-1)+[1],n,t,Fixed(r,flip),verify=check)
                assert chosen==flip
        assert max(abs(probs-check))<1e-11
        print('all-arc Born probabilities',d,len(check),max(abs(probs-check)))


def stars(n):
    d=58*n
    hub=d+60*n+1
    assert n>=2
    for j in range(n):
        active=list(range(d+60*j+1,d+60*j+61))
        for shift in (0,1):
            for seed in range(64):
                def direction(i):
                    return 1-2*(parity((seed%32)&i)^(seed//32))
                row=[]
                for slot in range(29):
                    left=58*j+2*slot+shift
                    sign=direction(slot)
                    defect=(j,shift,slot)==(0,0,20)
                    row.extend([sign*(left+1),(1 if defect else -1)*sign*((left+1)%d+1)])
                row.extend([direction(29)*hub,direction(30)*active[shift]])
                yield tuple(row)
        for a in range(6):
            yield tuple((-1)**(a+i)*v for i,v in enumerate(active))


def acquisition(source):
    checks=SignedFourChecks(source)
    counts=Counter(abs(a) for p in checks.slots for a in checks.slots[p])
    hub,=(v for v,k in counts.items() if k>128)
    direction=defaultdict(Counter)
    stars=defaultdict(list)
    for p,a,b in checks.model.rows:
        edge=tuple(sorted([abs(a),abs(b)]))
        h=1^int(a<0)^int(b<0)
        stars[abs(p)].append((p,edge))
        direction[edge][h]+=1
    graph=defaultdict(set)
    label={}
    active=[]
    for edge,c in direction.items():
        if hub in edge:
            assert sorted(c.values())==[32,32]
            continue
        assert len(c)==1
        (g,m),=c.items()
        a,b=edge
        if m==6:
            active.append((a,b,g))
            continue
        assert m==64
        label[edge]=g
        graph[a].add(b)
        graph[b].add(a)
    order=[min(graph)]
    while True:
        s=sorted(graph[order[-1]])
        assert len(s)==2
        v=s[0] if len(order)==1 or order[-2]!=s[0] else s[1]
        if v==order[0]:
            break
        assert v not in order
        order.append(v)
    assert len(order)==len(graph)
    edges=[tuple(sorted(pair)) for pair in zip(order,order[1:]+order[:1])]
    bits=[label[e] for e in edges]
    assert sum(bits)%2==1
    # A cheaper classical control can discard one edge from the hub's bank.
    matched=Counter()
    for rows in stars.values():
        last=[p for p,e in rows if hub in e]
        if not last:
            continue
        p,=last
        for t,e in rows:
            if t==p and hub not in e:
                matched[e]+=1
    skip=next(i for i,e in enumerate(edges) if matched[e]==64)
    old={hub:0}
    for a,b,g in active:
        old[a],old[b]=0,g
    old[order[0]]=0
    for i in range(len(order)-1):
        old[order[i+1]]=old[order[i]]^bits[i]^(i==skip)
    assert set(old)==set(checks.sites)
    return checks,order,bits,old


def physical(n,decorated):
    rng=Random(3643+decorated)
    printed=print_native(ordinary_rows(list(enumerate(stars(n)))),decorated)[2]
    hidden,_=transformed([c for pack in printed for c in pack],rng)
    del printed
    raw,kind,mapping=recover_printed_junctions(hidden)
    assert kind==decorated
    checks,cycle,signs,old=acquisition(raw)
    names=checks.sites
    at={v:i for i,v in enumerate(names)}
    N=len(names)
    d=len(cycle)
    assert N==118*n+1 and d==58*n
    masks=[sum(1<<at[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    target=odd_target(checks.model.rows,checks.pivots)
    sample,indices=near_square_sample(masks,N,rng)
    data=sum(1<<at[v] for v in cycle)
    assert not any(masks[i]&data for i in indices)
    losses=defaultdict(lambda:[0,0])
    noise=0
    for i in indices:
        damage=int(rng.randrange(1025)==0)
        noise+=damage
        h=(target>>i&1)^damage
        losses[masks[i]][1-h]+=1
    supports=[{v for v,j in at.items() if m>>j&1} for m in losses]
    assert sum(map(len,supports))==len(set().union(*supports))
    bound=F(45,16)*len(masks)
    def finish(bits,write=True):
        answer=optimal_word(checks.model.rows,bits)
        cost=literal_score(raw,answer)
        if write:
            native=_physical_word(hidden,raw,kind,mapping,answer,cost)
            assert literal_score(hidden,native)==cost and set(map(abs,mapping.values()))==set(native)
        return cost
    def spectator():
        x={v:rng.randrange(2) for v in names if v not in at_cycle}
        for support,(l0,l1) in zip(supports,losses.values()):
            a,b=HOT**l0,HOT**l1
            p=a/(a+b)
            h=int(rng.randrange(p.denominator)>=p.numerator)
            pivot=min(support)
            x[pivot]=0
            x[pivot]=h^(sum(x[v] for v in support)%2)
        return x
    at_cycle=set(cycle)
    assert finish(old)==0
    print('printed',n,decorated,len(hidden),N,d,len(masks),len(sample),len(indices),noise,bound,0)
    t=steps(d,N)
    both=set()
    for j in range(10):
        z,flip,p0=draw(signs,N,t,rng)
        fails=sum(u^v^h for u,v,h in zip(z,z[1:]+z[:1],signs))
        bits=spectator()
        bits.update(dict(zip(cycle,z)))
        v=finish(bits,False)
        assert 4*v<=64*fails+4*(16+45)*n
        if (v<bound) not in both:
            assert finish(bits)==v
            both.add(v<bound)
        print('coherent',j,flip,round(p0,10),fails,v,v<bound)
        if len(both)==2:
            break
    assert len(both)==2
    both={}
    for j in range(100):
        bits=spectator()
        bits.update({v:rng.randrange(2) for v in cycle})
        value=finish(bits,False)
        if (value<bound) not in both:
            assert finish(bits)==value
            both[value<bound]=value
        if len(both)==2:
            break
    assert len(both)==2
    print('direct pass and miss checked',j+1,both[True],both[False])


if __name__=='__main__':
    check_small()
    for decorated in (False,True):
        physical(2,decorated)
