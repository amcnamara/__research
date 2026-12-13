"""Force a positive-gap return with the actual prism weight in factored form."""

from collections import Counter
from fractions import Fraction
from itertools import product
from types import SimpleNamespace

import numpy as np

from check_exact_prism_sampling_across_late_sat_branches import (
    actual_program, CheckBundles, control, data)
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import (
    INTERNAL, pairs_selected)
from packed_names_for_both_paths_on_the_six_regular_guard import service_word
from paying_for_blue_fork_search_in_a_serial_prism import PaidPair, powered_pair


def gap_one(p,sel,mark):
    """Remove an occupied, unmeasured original site. Verify every edge type."""
    v = p.V
    service = service_word(p.program,sel)
    truth = service[p.rows]
    assert np.all(truth.sum(axis=1)==1)
    wanted = np.full(len(p.first),-1,dtype=np.int8)
    wanted[3:3+2*v:2] = service
    wanted[4:3+2*v:2] = 1-service
    wanted[3+2*v:3+3*v] = 2+np.argmax(truth,axis=1)
    digits = np.zeros((2,6),dtype=np.uint16)
    for b,k in product(range(2),range(-1,5)):
        x = p.fills[b,k][0]
        assert x.bit_count()==5 and pairs_selected(x,INTERNAL)==0
        assert not (x>>int(not b)&1)
        digits[b,k+1] = x
    wire = digits[p.first,wanted+1]
    w = np.empty(p.N,dtype=np.uint8)
    w[:len(p.old)] = p.old
    w[len(p.old):] = ((wire[:,None]>>np.arange(12,dtype=np.uint16))&1).ravel()
    u = int(np.argmax(p.old))
    i,j,b = p.links.T
    assert w[u]==1 and i.min()>=len(p.old) and j.min()>=len(p.old)
    w[u] = 0
    assert np.array_equal(w[i]^w[j],b)
    bits = int.from_bytes(np.packbits(w,bitorder="little"),"little")
    assert bits.bit_count()==len(p.old)//2+5*len(p.first)-1
    site,phase = p.probe
    assert (bits>>site&1)^phase==mark
    return bits


class Tape:
    """Choose the hot arm, force every thinning step and return a given seed."""
    def __init__(self,p,rule,bits):
        self.bits = bits
        self.floor = False
        self.n = p.N
        self.credit = rule.credit
        self.total = 1+rule.credit+2
        self.left = 7*(2*p.N+31)+p.V-p.N+len(p.links)
        self.paid = 20*(2*p.N+31)
        self.delivered = False

    def randrange(self,n):
        if not self.floor:
            assert n in (28,730)
            self.floor = True
            return 0
        assert self.left==0
        if n==self.credit+3:
            return 0
        assert n>self.total
        v = n-self.total
        self.total = n
        return v

    def getrandbits(self,k):
        if self.left:
            assert 0<k<=self.left
            self.left -= k
            return 0
        if self.paid:
            assert 0<k<=self.paid
            self.paid -= k
            return 0
        if not self.delivered:
            assert k==self.n
            self.delivered = True
            return self.bits
        assert k==1
        return 1


def registered(g,W,inv):
    program = actual_program(g.N,g.clauses,inv)
    rec = data(SimpleNamespace(program=program))
    reader = PaidPair(rec)
    p = CheckBundles(program)
    spare = len(p.first)-3-3*p.V
    rec.unit = 3**(spare+3)<<p.V
    # An already compatible uniform seed is fixed by every projected link.
    # Replay only this known input to the uniform map and energy evaluator.
    rec.fiber = SimpleNamespace(logical_count=1<<(p.N-len(p.links)),
        probe=p.probe,uniform_logical=lambda r:r.getrandbits(p.N))
    floor = -len(p.old)//2-5*len(p.first)
    for flag in range(2):
        h = reader.g
        exact = h.default if not flag else h.complete((0,)*g.N)
        selection = h.lift(exact)
        assert p.verify(selection,flag)==(0,flag)
        bits = gap_one(p,selection,flag)
        rec.law = SimpleNamespace(floor=floor,N=p.N,energy={bits:floor+1}.__getitem__)
        tape = Tape(p,reader.rule,bits)
        assert reader.draw_registered(tape)==(1,1^flag)
        assert tape.total==W+1 and tape.delivered
    print("positive-return tapes",g.N,W,inv,2*p.N+31,flush=True)


def small():
    """Rationally add every initial acceptance event for nonsingleton numerators."""
    class Reject(Exception):
        pass

    class Choices:
        def __init__(self,tape):
            self.entries = iter(tape)
        def randrange(self,m):
            s = next(self.entries,None)
            if s is None:
                assert m==2
                raise Reject
            size,x = s
            assert size==m and 0<=x<m
            return x
        def getrandbits(self,b):
            return self.randrange(1<<b)

    calls = 0
    for a,k,r in ((3,5,1),(5,6,2),(524643,27,3)):
        q = Fraction(a,2**k)**r
        # Eight equiprobable seeds, one default, three marked words.
        gaps = (0,0,1,0,2,0,3,1)
        rec = SimpleNamespace(unit=1,
            law=SimpleNamespace(energy=gaps.__getitem__,floor=0),
            fiber=SimpleNamespace(probe=(0,0),logical_count=8,
                                  uniform_logical=lambda rng:rng.getrandbits(3)))
        summed = Counter()
        def test(tape,prob,value=None):
            nonlocal calls
            calls += 1
            random = Choices(tape)
            try:
                out = powered_pair(lambda z:int(z.randrange(4)!=0),rec,random,a,k,r)
            except Reject:
                out = None
            assert out==value and next(random.entries,None) is None
            summed[value] += prob
        def put(tape,prob,b):
            for j in range(2):
                test(tape+[(2,j)],prob/2,(j,j^b))

        d = (a-1).bit_length()
        e = r*(k-d)-3
        for j in range(4):
            put([(2,1),(4,j)],Fraction(1,8),int(j!=0))
        path = [(2,0)]
        if e:
            test(path+[(2**e,1)],Fraction(2**e-1,2**(1+e)))
            path.append((2**e,0))
        w = Fraction(1,2**(1+e))
        test(path+[(4,1)],3*w/4)
        path.append((4,0))
        p = Fraction(a,2**d)**r
        test(path+[(2**(d*r),a**r)],w*(1-p)/4)
        path.append((2**(d*r),0))
        w = w*p/32
        for x,gap in enumerate(gaps):
            here = path+[(8,x)]
            if gap==0:
                test(here,w)
                continue
            if gap>1:
                scale = q**(gap-1)
                test(here+[(scale.denominator,scale.numerator)],w*(1-scale))
                put(here+[(scale.denominator,0)],w*scale,x&1)
            else:
                put(here,w,x&1)
        assert sum(summed.values())==1
        z = sum(q**g for g in gaps)
        for u,v in product(range(2),repeat=2):
            want = sum(q**g for g in gaps[u^v::2])
            assert summed[u,v]/(1-summed[None])==want/(2*z)
    print("non-unit numerator histories",calls,flush=True)


if __name__=="__main__":
    small()
    for j,(g,w) in enumerate(zip(control(),(11234,6806),strict=True)):
        registered(g,w,bool(j))
