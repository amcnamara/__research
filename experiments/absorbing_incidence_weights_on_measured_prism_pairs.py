"""Recognize a hard-core law only after summing measured private ports and absorbing incidences."""

from fractions import Fraction as F
from math import prod

import networkx as nx

from conditioning_on_exceptional_vertices_in_numbered_prism_laws import ExceptionalHardCore
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from mixed_private_gates_from_received_prism_observations import (
    eliminate_private, group_core, PrivateGateShore,
)
from perfect_matchings_in_received_exact_one_prism_ports import (
    port_tables, remove_forced, ReceivedMatchingReference,
)
from scaling_conflicting_ports_in_the_numbered_prism import select_frame


class AbsorbedShore:
    """All constants are logical multiplicities. The caller need not identify a single graph edge."""

    def __init__(self,law,old,logical):
        self.old,self.n=old,law.n
        size,raw=port_tables(law,old,logical)
        self.fixed,self.tables=remove_forced(raw)
        roots,factors,self.trace=eliminate_private(set(range(size))-self.fixed.keys(),self.tables)
        scalar,unary,binary=group_core(roots,factors)
        self.frame=select_frame(unary,binary)
        self.roots=tuple(roots)
        index={u:i for i,u in enumerate(roots)}
        self.graph=nx.empty_graph(len(roots))
        if any(not unary[u][self.frame[u]] for u in roots):
            raise ValueError("a proposed vacant unary vanishes")
        self.constant=scalar*prod(unary[u][self.frame[u]] for u in roots)
        self.raw=tuple(F(unary[u][1-self.frame[u]],unary[u][self.frame[u]]) for u in roots)
        activity=list(self.raw)
        for (u,v),table in binary.items():
            mask=2*self.frame[u]+self.frame[v]
            a,b,c,d=(table[i^mask] for i in range(4))
            if min(a,b,c)<=0:
                raise ValueError("the vacant slices must be positive")
            if not d:
                self.graph.add_edge(index[u],index[v])
            elif a*d!=b*c:
                raise ValueError("a full pair has nonzero determinant")
            self.constant*=a
            activity[index[u]]*=F(c,a)
            activity[index[v]]*=F(b,a)
        self.activity=tuple(activity)
        self.sectors=ExceptionalHardCore(self.graph,self.activity)

    restore=PrivateGateShore.restore

    def mass(self,tolerance):
        return self.constant*self.sectors.partition(tolerance)

    def draw(self,tolerance,rng):
        if len(self.sectors.sectors)==1 and not self.sectors.exceptions:
            # No exceptional choice, hence no need to approximate a normalizer for this step.
            chosen=self.sectors.sectors[0].unit.draw(rng,tolerance)
        else:
            chosen=self.sectors.draw(rng,tolerance)
        return self.restore({v:int(i in chosen) for i,v in enumerate(self.roots)},rng)


class AbsorbedReference(ReceivedMatchingReference):
    shore_type=AbsorbedShore

    def logical_draw(self,rng,*,epsilon=F(1,64)):
        epsilon=F(epsilon)
        if not 0<epsilon<1:
            raise ValueError("positive tolerance below one required")
        envelope=self.fiber.logical_count*self.law.q
        if not 0<envelope<=1:
            raise ValueError("expected a positive bounded hot envelope")
        tolerance=epsilon/(64*max(1,max(len(s.roots) for s in self.shores)))
        if len(self.shores)==1 and 2*envelope<=epsilon*self.shores[0].constant:
            return self.shores[0].draw(tolerance,rng)
        return self.choose_logical(rng,tolerance)


def draw_absorbed_word(printed,pins,observations,rng,*,weight=None,epsilon=F(1,64)):
    reader=NumberedCyclicSAT(printed)
    model=AbsorbedReference(reader,pins,observations,weight=weight)
    return reader.native.complete(model.draw(rng,epsilon=epsilon))
