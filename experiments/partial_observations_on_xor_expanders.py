"""Full physical XOR sampling when erased outputs have disjoint retained detours."""

from dataclasses import replace
from fractions import Fraction as F

from consistent_xor_expander_cut import ObservedCutStage, group_observations
from physical_xor_parent_law import decode_gate_body


def verify_detours(edges, observed, detours):
    """Walk one supplied retained route for each erased edge, with no occurrence reused."""
    if detours.keys() != edges.keys()-observed:
        raise ValueError("supply one detour for every unobserved output")
    used = set()
    for missing, path in detours.items():
        path = tuple(path)
        for g in path:
            if g not in observed or g in used:
                raise ValueError("each detour must use distinct observed edge occurrences")
            used.add(g)
        def reaches(start, target):
            for g in path:
                a,b = edges[g]
                if start not in (a,b):
                    return False
                start = b if start==a else a
            return start==target
        u,v = edges[missing]
        if not (reaches(u,v) or reaches(v,u)):
            raise ValueError("the detour does not connect the unobserved endpoints")


def square_erasures(edges):
    """Greedily pack vertex-disjoint four-cycles, with keys naming individual occurrences."""
    adj = {}
    for g,(u,v) in edges.items():
        adj.setdefault(u,[]).append((v,g))
        adj.setdefault(v,[]).append((u,g))
    used, detours = set(), {}
    for missing,(u,v) in edges.items():
        if u in used or v in used:
            continue
        ends = {w:g for w,g in adj[v] if w not in used and w not in (u,v)}
        found = False
        for a,first in adj[u]:
            if a in used or a in (u,v):
                continue
            for b,second in adj[a]:
                if b in ends and b!=a:
                    detours[missing] = (first,second,ends[b])
                    used.update((u,v,a,b))
                    found = True
                    break
            if found:
                break
    return detours


class PartialCutStage(ObservedCutStage):
    complete_observations = False
    observed_gap = F(1,5)

    def __init__(self, source, observations, detours=None):
        self.detours = detours
        super().__init__(source,observations)

    def parent_cut_exponent(self, copies, observations):
        if self.detours is None:
            return super().parent_cut_exponent(copies,observations)
        edges = {g:self.reads[g] for g in copies}
        verify_detours(edges,observations.keys(),self.detours)
        return F(1,5)


def from_partial_cut_clauses(clauses, spacer, demand_after, output_pins, demand_step=None, detours=None):
    """Observe a subset of printed output IDs. Optional routes use printed output IDs throughout."""
    body = decode_gate_body(clauses,spacer,demand_after,demand_step=demand_step)
    observed = group_observations(body,output_pins,complete=False)
    routes = None
    if detours is not None:
        group = {ids[0]:g for g,ids in enumerate(body.work_ids) if body.stage.base.groups[g].kind=="copy"}
        try:
            routes = {group[o]:tuple(group[t] for t in path) for o,path in detours.items()}
        except KeyError as exc:
            raise ValueError("a detour names an unknown printed output") from exc
    return replace(body,stage=PartialCutStage(body.stage,observed,routes))
