"""Recover a compatible positive scaling and sample conflicting signed prism gates."""

from fractions import Fraction as F
from math import prod

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from mixed_private_gates_from_received_prism_observations import (
    eliminate_private, group_core, PrivateGateShore,
)
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, port_tables, remove_forced,
)
from prism_shore_product_coins import _exp_negative
from subcritical_draws_on_reversed_prism_activities import (
    BranchKernel, BranchReference, tilt, toss,
)


def select_frame(unary,binary):
    """Force the location of every zero. Vote on strictly positive pairs at the remaining sites."""
    forced={}
    votes={v:[0,0] for v in unary}
    for (u,v),table in sorted(binary.items()):
        if not any(table):
            raise EmptyShore("a pair vanishes")
        zeros=[i for i,t in enumerate(table) if not t]
        if len(zeros)>1:
            raise ValueError("no frame with positive off-diagonals")
        if zeros:
            pos=zeros[0]^3
            for w,bit in ((u,pos//2),(v,pos%2)):
                if forced.setdefault(w,bit)!=bit:
                    raise ValueError("incompatible forbidden corners")
        elif table.count(max(table))==1:
            pos=table.index(max(table))
            votes[u][pos//2]+=1
            votes[v][pos%2]+=1
    for v,w in unary.items():
        forced.setdefault(v,int((votes[v][1],w[1])>(votes[v][0],w[0])))
    return forced


def scaled_tables(unary,binary,frame):
    """Simultaneously minimize all compensated activities at this fixed orientation."""
    weights={v:[F(w[f]),F(w[1-f])] for v,w in unary.items() for f in [frame[v]]}
    edges=[]
    for (u,v),table in sorted(binary.items()):
        mask=2*frame[u]+frame[v]
        a,b,c,d=(F(table[i^mask]) for i in range(4))
        if min(a,b,c)<=0 or d<0:
            raise ValueError("pair cannot be scaled at this orientation")
        left,right=max(2*c/a,d/b),max(2*b/a,d/c)
        weights[u][1]*=left
        weights[v][1]*=right
        edges.append((u,v,(a,b/right,c/left,d/(left*right))))
    return weights,edges


def endpoints(mu,table):
    a,b,c,d=table
    return c/a,(c+mu*d)/(a+mu*b)


def demand(v,active,pairs,rng,work):
    """Product gate uses the exact positive upper endpoint of each neighbor's response."""
    work.calls+=1
    mu=active[v]
    if not mu:
        return False
    edges=[(u,t) for u,t in pairs[v].items() if u in active]
    if not edges:
        return True
    values=[endpoints(active[u],t) for u,t in edges]
    gate=prod(max(row) for row in values)
    while True:
        work.products+=1
        if toss(gate,rng):
            for k,(p0,p1) in enumerate(values):
                if toss(min(p0,p1)/max(p0,p1),rng):
                    continue
                u=edges[k][0]
                child=yield u,tilt(v,active,edges,k)
                if child!=(p1>p0):
                    break
            else:
                return True
        if not toss(mu/(1+mu),rng):
            return False


class ScaledKernel(BranchKernel):
    limit=4
    request=staticmethod(demand)

    def __init__(self,weights,edges):
        super().__init__(weights,edges)
        for v,mu in self.active.items():
            for a,b,c,d in self.pairs[v].values():
                if b!=c or (a*d<=b*c and 2*b!=a):
                    raise ValueError("expected the maximal simultaneous scaling")
                if mu>2 and a*d>b*c:
                    raise ValueError("positive determinant at a high-activity site")


class ScaledShore:
    def __init__(self,law,old,logical):
        self.old,self.n=old,law.n
        size,raw=port_tables(law,old,logical)
        self.fixed,self.tables=remove_forced(raw)
        roots,factors,self.trace=eliminate_private(set(range(size))-self.fixed.keys(),self.tables)
        self.scalar,unary,binary=group_core(roots,factors)
        self.frame=select_frame(unary,binary)
        self.kernel=ScaledKernel(*scaled_tables(unary,binary,self.frame))

    restore=PrivateGateShore.restore
    draw_exact=PrivateGateShore.draw_exact


def fifth_vacancy_root(occupied_scaled,count,power,rng):
    """Product root with vacancy >= 1/5 and scaled occupation mean 5p/4."""
    if count<0 or power<max(1,count):
        raise ValueError("invalid number of sites or root power")
    if not count:
        return True
    def log_coin():
        i=rng.randrange(power)
        if i>=count:
            return False
        j=1
        while rng.randrange(5):
            j+=1
        return not rng.randrange(j) and all(occupied_scaled(i) for _ in range(j))
    return all(_exp_negative(log_coin,rng) for _ in range(4))


class ScaledReference(BranchReference):
    shore_type=ScaledShore

    def logical_draw(self,rng,*,work=None):
        return super().logical_draw(rng,work=work,product_root=fifth_vacancy_root)


def draw_scaled_word(printed,pins,observations,rng,*,weight=None,work=None):
    reader=NumberedCyclicSAT(printed)
    model=ScaledReference(reader,pins,observations,weight=weight)
    return reader.native.complete(model.draw(rng,work=work))
