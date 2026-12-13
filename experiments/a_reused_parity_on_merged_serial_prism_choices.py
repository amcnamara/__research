"""Read one binary functional of the recovered signed matching choices."""

from functools import cache
from itertools import combinations, product

import networkx as nx

from conditional_implication_moments import solve_gf2
from recovering_mixed_fork_starts_from_a_merged_prism_guard import (
    MixedMarker,Outside,equations,require)
from signed_exact_one_choices_at_the_merged_prism_marker import (
    WorklistGuard,either,matching)


def separate(by_scope):
    constraints = {}
    rows = []
    for scope,bad in sorted(by_scope.items()):
        good = set(product(range(2),repeat=len(scope)))-set(bad)
        try:
            rows.extend(equations(scope,good))
        except ValueError:
            constraints[scope] = bad
    return constraints,rows


def project_parity(rows,roots):
    """Eliminate auxiliary names before charging matching support."""
    keep = sum(1<<(x-1) for x in roots)
    pivot = {}
    for m,c in rows:
        while m:
            v = ((m&~keep) or m).bit_length()-1
            if v not in pivot:
                pivot[v] = m,c
                break
            n,d = pivot[v]
            m,c = m^n,c^d
        if not m and c:
            return None
    basis = [(m,c) for m,c in pivot.values() if not m&~keep]
    if len(basis)>1:
        raise Outside("more than one projected parity")
    return basis[0] if basis else (0,0)


def edge(x,y):
    return (x,y) if x<y else (y,x)


def short_support(graph,labels,bit):
    """A deterministic backstop only at logarithmic support."""
    if len(labels)>max(8,len(graph).bit_length()):
        raise Outside("need a general correct-parity implementation")
    for take in product(range(2),repeat=len(labels)):
        if sum(take)%2!=bit:
            continue
        chosen = {e for e,b in zip(sorted(labels),take) if b}
        used = set().union(*chosen)
        if len(used)!=2*len(chosen):
            continue
        left = graph.copy()
        left.remove_edges_from(labels)
        left.remove_nodes_from(used)
        pairs = nx.max_weight_matching(left,maxcardinality=True)
        if len(pairs)*2==len(left):
            return chosen|{edge(x,y) for x,y in pairs}
    return None


def small_shores(graph):
    """Find small sides separated by two non-bridge edges of one component."""
    limit = max(10,len(graph).bit_length())
    cuts = set()
    for component in nx.connected_components(graph):
        part = graph.subgraph(component)
        signatures = {}
        for j,circuit in enumerate(nx.cycle_basis(part)):
            for u,v in zip(circuit,circuit[1:]+circuit[:1]):
                e = edge(u,v)
                signatures[e] = signatures.get(e,0)|(1<<j)
        bins = {}
        for e,s in signatures.items():
            bins.setdefault(s,[]).append(e)
        for edges in bins.values():
            for left,right in combinations(edges,2):
                for side in nx.connected_components(nx.restricted_view(part,[],[left,right])):
                    if len(side)<=limit:
                        cuts.add(tuple(sorted(side)))
    return sorted(cuts,key=lambda x:(len(x),x))


def local_bits(graph,side,labels):
    side = frozenset(side)
    ends = [x for x in side for y in graph[x] if y not in side]
    require(len(ends)==2,"wrong two-edge boundary")

    @cache
    def visit(A):
        if not A:
            return frozenset({0})
        x = min(A)
        bits = set()
        for y in graph[x]:
            if y in A:
                shift = int(edge(x,y) in labels)
                bits.update(t^shift for t in visit(A-{x,y}))
        return frozenset(bits)

    out = set()
    for use in product(range(2),repeat=2):
        taken = {x for x,b in zip(ends,use) if b}
        if len(taken)==sum(use):
            out.update(visit(side-taken))
    return out


def cut_oracle(graph,labels,bit,history):
    """Strip invariant local labels. Matching existence itself stays on the whole graph."""
    live = set(labels)
    for side in small_shores(graph):
        S = set(side)
        here = {e for e in live if set(e)<=S}
        if not here:
            continue
        possible = local_bits(graph,S,here)
        if not possible:
            return None
        if len(possible)==1:
            offset, = possible
            live.difference_update(here)
            bit ^= offset
            history.append((side,here,offset))
    return short_support(graph,live,bit)


def solve(by_scope,stats,oracle=None):
    choices,rows = separate(by_scope)
    base = matching(choices,stats)
    if base is None:
        return None
    gate = stats["gate"]
    test = project_parity(rows,gate.taps)
    if test is None:
        return None
    mask,bit = test
    labels = set()
    for x,(a,b,t) in gate.taps.items():
        if mask>>(x-1)&1:
            labels.symmetric_difference_update({edge(a,b)})
            bit ^= t
    stats["parity"] = labels,bit
    stats["projected_equation"] = test
    stats['shores'] = []
    chosen = (cut_oracle(gate.graph,labels,bit,stats['shores']) if oracle is None
              else oracle(gate.graph,labels,bit))
    if chosen is None:
        return None
    require(nx.is_perfect_matching(gate.graph,chosen),"bad returned matching")
    require(sum(edge(x,y) in labels for x,y in chosen)%2==bit,"wrong requested parity")
    mate = {x:y for a,b in chosen for x,y in ((a,b),(b,a))}
    selected = gate.values(mate)
    z = solve_gf2(rows+[(1<<(x-1),b) for x,b in selected.items()])
    require(z is not None,"failed to restore parity auxiliaries")
    return {x:z>>(x-1)&1 for x in set().union(*by_scope)}


class ParityMarker(MixedMarker):
    """Use a supplied deterministic CPM solver or the bounded local implementation."""

    Guard = WorklistGuard

    def __init__(self,rec,*,oracle=None):
        def reader(by_scope,stats):
            try:
                return either(by_scope,stats)
            except Outside:
                return solve(by_scope,stats,oracle)
        super().__init__(rec,solver=reader)
