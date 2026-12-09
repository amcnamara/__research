"""Sharp public coin budgets, pointwise private marginals and complete numbered SAT returns."""
from fractions import Fraction as F
from itertools import permutations,product
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost,printed
from check_shared_first_sites_on_numbered_parallel_sat_cells import conserved,raw_input,source_with_shared_sites
from common_fair_coins_on_two_received_sat_blocks import (
    TwoBlockCoins,binary_joint,partition_joint,pattern_slot,shell_law,slot_chance,uniform_joint,
)
from finite_packing_of_shared_bank_sat_words import budget,conditional_shells


def small_vertices():
    checks=0
    for m in range(1,6):
        probs=[F(k,2*m) for k in range(2*m+1)]
        for x in probs:
            a=tuple(slot_chance(x,m,i) for i in range(m))
            for y in probs:
                bs=set(permutations(slot_chance(y,m,i) for i in range(m)))
                actual=max(sum(u*v for u,v in zip(a,b))/m for b in bs)
                assert actual==uniform_joint(x,y,m)
                assert min(x,y)-actual<=F(1,4*m)
                checks+=len(bs)
    for i,j,k in product(range(1,12),repeat=3):
        x,y,t=F(i,12),F(j,12),F(k,12)
        def endpoints(z):
            low=max(0,(z-(1-t))/t)
            high=min(1,z/t)
            return [(a,(z-t*a)/(1-t)) for a in (low,high)]
        best=max(t*a*b+(1-t)*c*d for a,c in endpoints(x) for b,d in endpoints(y))
        assert best==binary_joint(x,y,t)
        checks+=4
    print("labelled feasible extreme comparisons",checks,flush=True)


def plot_rows(p,s,t):
    rows=[]
    costs=patterns=0
    for a in range(16):
        counts=conditional_shells(15,0,a,0,p)
        assert sum(counts)==1<<14
        left,law0=shell_law(counts,s)
        right,law1=shell_law(counts,t)
        sums=[]
        for block,law in ((s,law0),(t,law1)):
            # Every positive tuple, including the filled residual masses, contributes its true cost.
            for flag,part in enumerate(law):
                assert all((sum(key)<=budget(block))==bool(flag) and w>0 for key,w in part.items())
            sums.append({sum(key) for part in law for key in part})
        for x,y in product(*sums):
            assert (x+y<=budget(s+t))==((x<=budget(s)) and (y<=budget(t)))
            costs+=1
        patterns+=sum(map(len,law0))*sum(map(len,law1))
        for n in (1,4,8,16,32):
            for chance,law in ((left,law0),(right,law1)):
                # Check every full tuple's probability after the independent conditional refill.
                flags=[slot_chance(chance,n,i) for i in range(n)]
                for flag,part in enumerate(law):
                    chance_flag=sum(flags,F(0))/n if flag else 1-sum(flags,F(0))/n
                    for weight in part.values():
                        assert chance_flag*weight/sum(part.values())==weight/sum(counts)
        rows.append((F(comb(15,a),1<<15),left,right))
    return rows,costs,patterns


def finite_thresholds(p,s,t):
    rows,costs,patterns=plot_rows(p,s,t)
    def average(fn):
        return sum(w*fn(a,x,y) for a,(w,x,y) in enumerate(rows))
    opt=average(lambda a,x,y:min(x,y))
    values=[average(lambda a,x,y:uniform_joint(x,y,1<<b)) for b in range(14)]
    first=next(b for b,v in enumerate(values) if v>=F(2,3))
    exact=values.index(opt)
    assert (first,exact)==((5,5) if not p else (3,13))
    assert all(x<=y for x,y in zip(values,values[1:]))
    weak=average(lambda a,x,y:uniform_joint(x,y,comb(15,a)))
    assert weak>F(2,3)
    # Rank is a bijection on each actual binomial orbit.
    sites=list(range(15))
    ranks=[set() for _ in range(16)]
    for word in range(1<<15):
        cells,r=pattern_slot(word,sites)
        assert 0<=r<cells
        ranks[word.bit_count()].add(r)
    assert all(len(z)==comb(15,a) for a,z in enumerate(ranks))
    knots={F(0),F(1),F(1,2)}
    for _,x,y in rows:
        knots.update((x,y,1-x,1-y))
    biased,theta=max((average(lambda a,x,y:binary_joint(x,y,t)),t) for t in knots if t<=F(1,2))
    if not p:
        assert average(lambda a,x,y:binary_joint(x,y,F(17,32)))==opt==biased
        assert (costs,first)==(188,5)
    else:
        assert biased==F(184766597083643,281155471409152)<F(2,3) and theta==F(1979,4096)
        cut1,cut2,cut3=F(1979,4096),F(4027,8192),F(2,3)
        three=(cut1,cut3-cut1,1-cut3)
        four=(cut1,cut2-cut1,cut3-cut2,1-cut3)
        price3=average(lambda a,x,y:partition_joint(x,y,three))
        assert F(2,3)<price3<opt==average(lambda a,x,y:partition_joint(x,y,four))
        assert (costs,first)==(233,3)
        # These are the only three positive weights up to relabelling able to realize
        # both unequal, noncomplementary equal-marginal conditional probabilities.
        for weights in ((cut1,cut2,1-cut1-cut2),(cut1,cut2-cut1,1-cut2)):
            subset={sum(w for i,w in enumerate(weights) if mask>>i&1) for mask in range(8)}
            _,x,y=rows[7]
            assert not any(min(x,y)<=r<=max(x,y) for r in subset)
        print("odd three atoms, fixed biased bit, exact four atoms",price3,biased,opt,flush=True)
    print("parity, cost and tuple pairs, first passing/exact budgets",p,costs,patterns,first,exact,
          "adjacent rates, optimum, count-only",values[first-1],values[first],opt,weak,flush=True)


class PublicTape:
    def __init__(self,seed):
        self.random=Random(seed)
        self.bits=[]
    def getrandbits(self,k):
        self.bits.append(k)
        return self.random.getrandbits(k)


def named(n,p,decorated):
    raw=printed(source_with_shared_sites(15,0,cells=n),decorated)
    initial,incoming=raw_input(raw,p,n)
    constructor=TwoBlockCoins(raw.printed,range(len(raw.rows)),incoming)
    direct,direct_word=constructor.read.signed_word()
    assert cost(raw,incoming)==initial and cost(raw,direct_word)==direct==0
    rng=Random(8166)
    tape=PublicTape(20611)
    left,right=Random(2161405),Random(912562)
    k=3 if p else 5
    outcomes=[]
    for b,coarse in ((0,False),(k-1,False),(k,False),(0,True)):
        for _ in range(3):
            idx=len(tape.bits)
            loss,word,flags,shared,slot=constructor.draw(b,rng,tape,left,right,count_only=coarse)
            conserved(constructor.read,word)
            assert (tape.bits[idx:]==([] if coarse else [b]))
            assert cost(raw,word)==loss and (16*loss<495*n)==all(flags)
            outcomes.append((b,coarse,loss,flags))
    assert any(all(r[-1]) for r in outcomes) and any(not all(r[-1]) for r in outcomes)
    print("received",p,decorated,len(raw.printed),checksum(raw.printed),"incoming/direct",initial,direct,
          "strict costs",[(r[0],r[1],r[2]) for r in outcomes],flush=True)
    return outcomes


if __name__=="__main__":
    small_vertices()
    for p,s,t in ((0,11,15),(1,6,10)):
        finite_thresholds(p,s,t)
        assert named(s+t,p,False)==named(s+t,p,True)
