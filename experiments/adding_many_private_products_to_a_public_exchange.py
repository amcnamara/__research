"""Constant and conditional shifts on exactly the same legal inputs.

A core is used repeatedly. Internal satisfiability and all control signs
are hidden from the chooser. The producer is used for verification only.
"""
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel
from choosing_an_address_by_conditional_clause_symmetries import (
    apply, local, offer, select,
)
from finding_an_exchange_direction_without_the_two_public_words import candidates
from forced_public_choices_in_two_activation_halves import ternary
from guarding_two_constant_words_with_four_literal_clauses import partitions, violations
from recovering_a_witness_from_an_unsigned_public_duration import ok, product_gate
from testing_public_exchange_directions_after_hidden_gates import source


class Copies:
    def __init__(self,m,source,n,core,r):
        self.m,self.core,self.n,self.r=m,core,n,r
        self.width=1+n+2*len(core)+2*m
        self.last=m+r*self.width
        self.rows=list(source)
        for b in range(r):
            g=self.guard(b)
            for j in range(1,n+1):
                self.rows.extend(ternary((g,-g-j),self.last))
            h=g+n
            for c in core:
                a,v,d,e=[t+(g if t>0 else -g) for t in c]
                self.rows.extend(product_gate(-h-1,-a,-v,self.last))
                self.rows.extend(product_gate(-h-2,-d,-e,self.last))
                self.rows.append((-g,h+1,h+2))
                h+=2
            for j in range(1,m+1):
                self.rows.extend(product_gate(h+1,j,g,self.last))
                self.rows.extend(product_gate(h+2,-j,g,self.last))
                self.rows.extend([(-g,h+1,h+2),(-g,-h-1,-h-2)])
                h+=2
            assert h==g+self.width-1

    def guard(self,b):
        return self.m+1+self.width*b

    def track(self,x,y,live):
        """Same active pattern everywhere. The rest stay dormant."""
        def vals(t):
            return (y>>(abs(t)-1)&1)^(t<0)
        flags={}
        for a in (0,1):
            u=a|(y if a else 0)<<1
            j=1+self.n
            for c in self.core:
                for s,t in (c[:2],c[2:]):
                    v=(vals(s)|vals(t)) if a else int(s<0 or t<0)
                    u|=v<<j
                    j+=1
            for i in range(self.m):
                if a:
                    u|=1<<(j+1-(x>>i&1))
                j+=2
            assert j==self.width
            flags[a]=u
        return x|sum(flags[live>>b&1]<<(self.guard(b)-1) for b in range(self.r))


def single():
    n,r,w=source(1)
    for v in (1,2):
        F=r+list(product_gate(24,v,9,24))
        true=[x|(((x>>(v-1)&1)&(x>>8&1))<<23) for x in w]
        for seed in range(73,77):
            col,R=rename(24,F,Random(seed))
            info={}
            j,f=offer(24,R,info)
            assert info["controls"]==1 and info["slopes"]==1
            assert info["rank"]==("one",abs(col[v]))
            a,b=[relabel(x,col) for x in true]
            assert apply(f,a)==b and apply(f,b)==a and (a^b)>>(j-1)&1
            assert all(ok(R,x) for x in (a,b))
    print("recovered all eight single-product inputs",flush=True)


def small(r,seed):
    m,F,W=source(1)
    p=Copies(m,F,8,partitions(8,81),r)
    assert min(violations(p.core,[0]+[y>>i&1 for i in range(8)]) for y in range(256))==2
    true=[p.track(x,0,0) for x in W]
    assert true[0]^true[1]==W[0]^W[1]
    rng=Random(seed)
    cols,R=rename(p.last,p.rows,rng)
    info={}
    j,terms=offer(p.last,R,info)
    a,b=[relabel(x,cols) for x in true]
    assert all(ok(R,x) for x in (a,b))
    assert apply(terms,a)==b and apply(terms,b)==a and (a^b)>>(j-1)&1
    assert info["controls"]==r and info["slopes"]==22*r
    assert {z for _,z in terms if z}=={abs(cols[p.guard(i)]) for i in range(r)}
    if r<=2:
        # No constant shift on the prepared, unsigned or signed table.
        assert select(p.last,local(p.last,R),set()) is None
        assert 0 in candidates(p.last,R,{},depth=0)
    print("paired",r,p.last,len(R),info,flush=True)


if __name__=="__main__":
    single()
    for r in (1,2,7):
        small(r,17+r)
