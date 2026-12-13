"""Exhaust the smaller tensor decoder and check the interpolation interface."""

from fractions import Fraction as F
from itertools import chain, product
from random import Random

from deterministic_tensor_lists_for_affine_prism_votes import (
    BASE, TARGET, BinaryLists, hard_distance, scalar_interpolate,
)
from majority_on_uniform_reached_regular_syndromes import Evaluation, LinearForms, cost
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters


def tensor():
    dec = BinaryLists(LinearForms(4),2)
    assert dec.width==16 and dec.allowed==3
    words = []
    for images in product(range(4),repeat=2):
        words.append(tuple(chain.from_iterable(
            dec.base.words[z] for z in (0,*images,images[0]^images[1]))))
    for center in product((0,1),repeat=16):
        assert set(dec.hard(center)) == {w for w in words if hard_distance(center,w)<=3}
    rng = Random(451)
    for i in range(1024):
        center = tuple(rng.choice((None,0,1)) for _ in range(16))
        assert set(dec.errors_and_erasures(center)) == {w for w in words if cost(center,w)<=6}
    print("binary centers",65536,"erasure centers",1024,"anchor branches",dec.trials)


def multiplicities():
    for q,dim in ((16,2),(64,1)):
        code = Evaluation(q,Field(q).modulus,dim)
        for data in product((0,1),repeat=dim):
            word = list(code.encoding(data))
            for i in range(0,len(word),11):
                word[i] ^= 1
            got = scalar_interpolate(code,tuple(word),F(1,10))
            assert got == (code.encoding(data),)
    print("actual Hasse interpolation and coefficient recovery",6)


def budgets():
    for den in (8,10,100,1000,10**6):
        d,m,q,_ = parameters(123,F(1,den))
        assert q>=64*max(m,123)
        wt = q//64
        h = 33*q//wt
        assert h == 2112
        assert (h+1)*(33*q+1)-wt*h*(h+1)//2 > q*256**2//2
        assert (256*(1-2*F(43,100))-2)*q > 33*q
        rates = [(TARGET+F(d-1-j,256*(d-1)))*BASE**(j-1) for j in range(1,d)]
        assert rates[0] < F(43,100) and rates[-1] == TARGET*BASE**(d-2)
        for j in range(1,d-1):
            assert rates[j] < min(rates[0]*BASE**j, rates[j-1]*BASE)
    print("fixed tensor orders",5,"scalar list bound",2112)


if __name__=="__main__":
    budgets()
    multiplicities()
    tensor()
