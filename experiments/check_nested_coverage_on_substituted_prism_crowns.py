"""Check nested reconstruction against standalone counts and signed original filling tables."""

from fractions import Fraction as F
from random import Random

import networkx as nx

from check_required_cliques_in_signed_measured_prism_conflicts import exact
from check_shared_matching_ports_on_the_numbered_sat_prism import arguments, reject
from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout
from nested_coverage_in_measured_prism_conflicts import NestedShore, nest, select
from required_cliques_in_signed_measured_prism_conflicts import ModuleShore
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism


def power(h):
    base = nx.complete_bipartite_graph(4, 4)
    base.remove_edges_from((i, i+4) for i in range(4))
    graph = nx.empty_graph(1)
    a, b = 1, 1
    for _ in range(h):
        size = len(graph)
        graph = nx.relabel_nodes(nx.lexicographic_product(base, graph),
                                 {(u, v): size*u+v for u in base for v in graph})
        a, b = 2*((1+a)**4-1)+4*a*a, b*((1+a)**3+a)
    q = frozenset((0, 5*8**(h-2), 5*8**(h-1)))
    return graph, q, a, b


def compressed(depth):
    graph, q, a, b = power(depth)
    rng = Random(5418+depth)
    names = dict(enumerate(rng.sample(range(9*len(graph)), len(graph))))
    graph = nx.relabel_nodes(graph, names)
    request = frozenset(names[v] for v in q)
    weights = {v: F(1) for v in graph}
    assert nest(graph, weights, ()).mass == a
    for t in (F(1,32), F(1), F(32)):
        weights[names[0]] = t
        tree = nest(graph, weights, (request,))
        assert tree.mass == b*(2+t)
        for _ in range(8):
            S = select(tree, False, rng)
            assert len(S & request) == 1 and not graph.subgraph(S).number_of_edges()
    print("shuffled sites, nonempty, singleton, triangle", len(graph), a, b, 3*b, flush=True)


def signed():
    g, Q, _, b = power(2)
    rng = Random(67)
    gauge = {v: rng.getrandbits(1) for v in g}
    rows = [tuple((v, gauge[v]) for v in pair) for pair in sorted(g.edges)]
    rows.append(tuple((v, gauge[v]) for v in sorted(Q)))
    rng.shuffle(rows)
    job = GuardedPrism(None, *port_layout(len(g), rows, reserve=0))
    law, old, logical = arguments(job)
    reject("more than two", ModuleShore, law, old, logical)
    sh = NestedShore(law, old, logical)
    assert sh.mass(None) == job.ground_factor*3*b
    assert len(sh.required) == 1 and sh.required[0] == Q
    assert nx.is_isomorphic(sh.graph, g)
    for bit in (0, 1):
        site, d = job.probe
        extra = (None, 1 << site, bit ^ d ^ gauge[0])
        arm = NestedShore(law, old, logical+[extra])
        assert arm.mass(None) == job.ground_factor*(2-bit)*b
    for _ in range(12):
        w = sh.draw(None, rng)
        assert all(((w >> u) ^ (w >> v)) & 1 == d for u, v, d in job.checks)
        bits = [(w >> site & 1) ^ d ^ gauge[i] for i, (site, d) in enumerate(job.taps)]
        assert not any(bits[u] and bits[v] for u, v in g.edges)
        assert sum(bits[v] for v in Q) == 1
        assert bits[0] == (w >> job.probe[0] & 1) ^ job.probe[1] ^ gauge[0]
    print("signed rows, logical joins, normalized masses for probe zero and one",
          len(rows), len(logical), 2*b, b, flush=True)


def random_modules():
    rng = Random(4777)
    for step in range(96):
        small = nx.gnp_random_graph(4, .5, seed=rng)
        inner = nx.gnp_random_graph(3, .5, seed=rng)
        g = nx.convert_node_labels_to_integers(nx.lexicographic_product(small, inner))
        weights = {v: F(rng.randint(1, 5), rng.randint(1, 5)) for v in g}
        cliques = [frozenset(q) for q in nx.enumerate_all_cliques(g) if len(q) <= 3]
        required = [rng.choice(cliques) for _ in range(step % 6)]
        result = nest(g, weights, required)
        assert result.mass+int(not required) == exact(g, weights, required)
    print("independent weighted twelve-site censuses", step+1, flush=True)


if __name__ == "__main__":
    random_modules()
    compressed(2)
    compressed(3)
    signed()
