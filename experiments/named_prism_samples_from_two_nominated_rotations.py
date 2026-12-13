"""One-shore reciprocal prisms. Count the recovered conflict graph or use degree-five recursion."""
from fractions import Fraction as Q

import networkx as nx

from independent_sets_on_paired_rotation_contacts import PairedRotations
from perfect_matchings_in_received_exact_one_prism_ports import rational_index
from reading_independent_set_laws_from_numbered_prism_measurements import UnitHardCore


def thermal(model,rng,epsilon=Q(1,100),estimate=None):
    """An estimator takes (graph,relative tolerance,failure bound,rng).
    It must handle induced graphs. With no estimator use the degree-five reader.
    """
    if not 0<epsilon<1:
        raise ValueError("expected a tolerance in (0,1)")
    cells = PairedRotations(model.triples,model.marker)
    graph = cells.graph
    size = len(graph)
    tol = Q(epsilon)/(64*(size+2))
    order = tuple(graph)
    if estimate is None:
        small = nx.relabel_nodes(graph,{v:i for i,v in enumerate(order)})
        solver = UnitHardCore(small,[1]*size)
        # The partition multiplication uses the per-step marginal tolerance.
        partition = solver.partition(tol/(8*size)) if size else Q(1)
        def choose():
            return {order[i] for i in solver.draw(rng,tol)}
    else:
        def count(remaining):
            if not remaining:
                return Q(1)
            ans = Q(estimate(graph.subgraph(remaining).copy(),tol,tol,rng))
            return min(1<<len(remaining),max(1,ans))
        partition = count(order)
        def choose():
            remaining = set(graph)
            support = set()
            for v in order:
                if v not in remaining:
                    continue
                remaining.remove(v)
                yes = remaining-set(graph[v])
                if rational_index((count(remaining),count(yes)),rng):
                    support.add(v)
                    remaining = yes
            return support

    law,fiber = model.law,model.fiber
    mass = model.unit*partition
    budget = fiber.logical_count*law.q
    while True:
        if not rational_index((mass,budget),rng):
            return model.lift(cells.lift(choose()),rng)
        w = fiber.uniform_logical(rng)
        gap = law.energy(w)-law.floor
        if gap<0:
            raise ArithmeticError("lower energy than the registered ground")
        if gap and rng.randrange(law.q.denominator**(gap-1))<law.q.numerator**(gap-1):
            return fiber.lift(w,rng)


def activation_probability(model):
    """One probability within 1/4 of the true thermal XOR for a nominated rotation."""
    t = PairedRotations(model.triples,model.marker)
    if t.arity==0:
        raise ValueError("the silent marker needs a joint vacancy comparison")
    flag = t.arcs[t.marker_cell][t.arity-1]
    if flag in t.loops:
        p = Q(0)
    elif t.graph.degree(flag)==0:
        p = Q(1,2)
    else:
        p = Q(1,4)
    if (1<<(len(t.graph)+1))*model.law.q*model.fiber.logical_count>=1:
        raise ValueError("need the registered thermal reserve")
    return 1-p if model.inverted else p


def third_probability(model):
    """TV at most 1/3, including the thermal correction and the exact lower endpoint."""
    t = PairedRotations(model.triples,model.marker)
    if t.arity:
        return activation_probability(model)
    if 3*(1<<len(t.graph))*model.law.q*model.fiber.logical_count>=1:
        raise ValueError("need the registered thermal reserve")
    a,b = t.arcs[t.marker_cell]
    isolated = a in t.graph and b in t.graph and t.graph.degree(a)==t.graph.degree(b)==1
    p = Q(1 if isolated else 2,3)
    return 1-p if model.inverted else p
