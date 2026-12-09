"""Exact common-coin costs for two fixed conditional laws on the received SAT cell pair."""
from fractions import Fraction
from functools import cache
from math import comb

from finite_packing_of_shared_bank_sat_words import budget, conditional_shells
from received_shared_sites_on_three_parallel_sat_cells import complete_shell_law, mask, weighted_choice
from synchronizing_finite_shared_bank_sat_words import SynchronizedBankWords, registered_packing


def slot_chance(probability, slots, index):
    if slots<1 or not 0<=index<slots or not 0<=probability<=1:
        raise ValueError("invalid public slot or private event probability")
    return min(Fraction(1),max(Fraction(0),slots*probability-index))


def uniform_joint(x, y, slots):
    if slots<1 or not 0<=x<=1 or not 0<=y<=1:
        raise ValueError("invalid uniform coupling parameters")
    left,right=sorted((slots*Fraction(x),slots*Fraction(y)))
    low,high=int(left),int(right)
    return (left if low<high else low+(left-low)*(right-high))/slots


def first_atom(x,y,t):
    """Fill the atom of mass t first in both marginals."""
    x,y=sorted((Fraction(x),Fraction(y)))
    if t==0 or t==1:
        return x*y
    if t<x:
        return t+(x-t)*(y-t)/(1-t)
    if t>y:
        return x*y/t
    return x


def binary_joint(x,y,t):
    if not 0<=t<=1:
        raise ValueError("a common bit needs a probability in [0,1]")
    return max(first_atom(x,y,t),first_atom(x,y,1-t))


def partition_joint(x,y,weights):
    """Use a shared atom, in the given order, and independent private uniforms within it."""
    if any(w<=0 for w in weights) or sum(weights)!=1:
        raise ValueError("the public probabilities must give a partition of one")
    total=0
    offset=0
    for width in weights:
        def allocated(t):
            return max(0,min(width,t-offset))
        total+=allocated(x)*allocated(y)/width
        offset+=width
    return total


@cache
def shell_law(counts, n):
    law=complete_shell_law(counts,n,registered_packing(counts,n))
    passing={t:w for t,w in law.items() if w>0 and sum(t)<=budget(n)}
    failing={t:w for t,w in law.items() if w>0 and sum(t)>budget(n)}
    return Fraction(sum(passing.values()),sum(counts)),(failing,passing)


def draw_flag(probability,rng):
    return rng.randrange(probability.denominator)<probability.numerator


def pattern_slot(shared,sites):
    positions=[j for j,site in enumerate(sites) if (shared>>site)&1]
    return comb(len(sites),len(positions)),sum(comb(v,j+1) for j,v in enumerate(positions))


class TwoBlockCoins:
    def __init__(self,numbered,addresses,incoming):
        old=SynchronizedBankWords(numbered,addresses,incoming)
        self.read,self.sizes=old.reader,tuple(old.sizes)
        if self.sizes!=((6,10) if self.read.p else (11,15)):
            raise ValueError("the two-block cost equivalence was checked for the registered split")
        self.sites=self.read.common[0]+self.read.common[1]

    def draw(self,bits,shared_rng,public_rng,left_rng,right_rng,*,count_only=False):
        if bits<0 or (count_only and bits):
            raise ValueError("invalid common randomness budget")
        shared=self.read.draw_shared(shared_rng)
        if count_only:
            size,index=pattern_slot(shared,self.sites)
        else:
            size,index=1<<bits,public_rng.getrandbits(bits)
        return self.draw_at(shared,size,index,left_rng,right_rng)

    def draw_at(self,shared,slots,index,left_rng,right_rng):
        a,b=[(shared&mask(s)).bit_count() for s in self.read.common]
        counts=conditional_shells(*self.read.h,a,b,self.read.p)
        shells=[]
        flags=[]
        private=[]
        for n,local in zip(self.sizes,(left_rng,right_rng),strict=True):
            chance,laws=shell_law(counts,n)
            flag=draw_flag(slot_chance(chance,slots,index),local)
            flags.append(flag)
            chosen=list(weighted_choice(laws[flag],local))
            local.shuffle(chosen)
            shells.extend(chosen)
            private.extend([local]*n)
        loss,word=self.read.fill(shared,shells,None,private_rngs=private)
        if (16*loss<495*sum(self.sizes))!=all(flags):
            raise ArithmeticError("the physical threshold disagrees with its checked support pair")
        return loss,word,tuple(flags),shared,index
