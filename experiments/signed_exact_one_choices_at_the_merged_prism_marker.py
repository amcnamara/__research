"""Lift a matching on recovered fork choices to one truly priced active group."""

from itertools import product
from types import SimpleNamespace

import networkx as nx

from recovering_mixed_fork_starts_from_a_merged_prism_guard import (
    MixedMarker, Outside, SignedGuard, solve_affine)
from check_received_xor_groups_on_the_cubic_prism_torus import residual
from signed_prism_ports_as_general_perfect_matchings import EmptyShore, PortGraph


def matching(by_scope,stats):
    """Apply the existing signed-port test at unit weights, for existence only."""
    gate = PortGraph()
    for scope,bad in sorted(by_scope.items()):
        if len(scope)!=3:
            raise Outside("expected a ternary choice")
        words = {x:(x,) for x in product((0,1),repeat=3) if x not in bad}
        try:
            gate.add_row(SimpleNamespace(roots=scope,words=words))
        except ValueError as e:
            raise Outside("not a translate of exactly-one") from e
    if not all(len(p)==2 for p in gate.ends.values()):
        raise Outside("need two separate uses of each signed choice")
    stats["gate"] = gate
    try:
        gate.finish()
    except EmptyShore:
        stats["deficiency"] = "odd parity"
        return None
    pairs = nx.max_weight_matching(gate.graph,maxcardinality=True)
    stats["deficiency"] = len(gate.graph)-2*len(pairs)
    if stats["deficiency"]:
        return None
    mate = {u:v for pair in pairs for u,v in (pair,tuple(reversed(pair)))}
    return gate.values(mate)


def either(by_scope,stats):
    try:
        return solve_affine(by_scope,stats)
    except Outside:
        return matching(by_scope,stats)


class WorklistGuard(SignedGuard):
    def propagate(self,bit):
        if bit==1:
            return residual(self)
        return super().propagate(bit)


class MatchingMarker(MixedMarker):
    Guard = WorklistGuard

    def __init__(self,rec):
        super().__init__(rec,solver=either)
