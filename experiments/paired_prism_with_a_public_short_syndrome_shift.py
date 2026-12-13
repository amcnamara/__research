"""Add public (a,a,0) triples to a printed regular affine prism.

The reader obtains the extended public layout, a fixed linear form for a,
the number of original compressed bits and the old decoder. A sampled
address consists of exactly one syndrome with an announced translation.
"""
from copy import copy

from decode_a_received_marked_regular_syndrome import representative, syndrome
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def pack(bits):
    return int.from_bytes(bytes(sum(b << j for j,b in enumerate(bits[i:i+8]))
                                for i in range(0,len(bits),8)), "little")


class PublicShift:
    def __init__(self,b,checks,target,marker,triples,mode,*,extra=None,k=None):
        if mode<=0 or mode>>b or marker>>b or any(x>>b for x in checks):
            raise ValueError("forms on original positions required")
        w = b//1024 if extra is None else extra
        if w<=0 or w%8 or (extra is None and b%1024):
            raise ValueError("number of extra triples must be a positive multiple of eight")
        self.b,self.mode,self.w = b,mode,w
        self.charges = tuple((i,i+1,i+2) for i in range(b,b+3*w,3))
        rows = list(checks)
        for x,y,z in self.charges:
            rows.extend((mode | (1<<x), (1<<x) | (1<<y), 1<<z))
        core = TernaryLift(b+3*w,rows,marker,target)
        template = ExactRegular(core,tuple(triples)+self.charges)
        m = self.layout = copy(template)
        m.k = b*b if k is None else k
        m.size = m.k*m.c.size+8*m.fixed
        m.t = m.size//8
        m.finish = m.fixed+3*m.k*len(m.triples)
        self.first_row = m.finish-w*(3*m.k-2)
        self.first_site = m.finish-w*3*m.k
        self.shift = bytearray(m.size)
        for i in m.ones:
            self.shift[i] = 1
        if not any(self.shift) or m.k<2:
            raise ValueError("nonzero shift and at least two layers required")

    def lift(self,word):
        if word<0 or word>>self.b:
            raise ValueError("expected original dense word")
        if (word & self.mode).bit_count()%2:
            word |= sum((1<<x)|(1<<y) for x,y,_ in self.charges)
        return self.layout.lift(word)

    def observed(self,address):
        """One disjoint row per layer of each added triple."""
        m = self.layout
        return bytearray(address[self.first_row+i*(3*m.k-2)+3*j]
                         for i in range(self.w) for j in range(m.k))

    def recover(self,rhs,decoder):
        """One fixed margin on original chains. Recheck every physical bit."""
        m = self.layout
        if decoder.width!=self.b:
            raise ValueError("the decoder reads only the original positions")
        rep = representative(m,rhs)
        if rep is None:
            return None
        obs = [0]*self.b
        for i,triple in enumerate(m.triples[:-self.w]):
            for j,site in enumerate(triple):
                start = m.fixed+3*i*m.k+j
                count = sum(rep[start:start+3*m.k:3])
                obs[site] = None if 2*abs(m.k-2*count)<=m.k else int(2*count>m.k)
        for table in decoder.candidates(tuple(obs)):
            extension = self.lift(pack(decoder.encode(table)))
            proposed = bytearray(a^b for a,b in zip(rep,extension,strict=True))
            if sum(proposed)<=m.t and syndrome(m,proposed)==rhs:
                return proposed
        return None

    def verify(self,address,decoder):
        """Only the layout, decoder and one address. Return both witnesses."""
        a = self.recover(address,decoder)
        if a is None:
            return None
        mate = bytearray(x^y for x,y in zip(address,self.shift,strict=True))
        b = self.recover(mate,decoder)
        if b is None:
            return None
        mode = a[self.first_site]^b[self.first_site]
        sign = a[self.layout.marker]^b[self.layout.marker]
        return mode,sign,a,b
