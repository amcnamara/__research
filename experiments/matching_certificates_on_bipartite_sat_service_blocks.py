"""Pack disjoint terminal paths and construct words on cubic bipartite service graphs."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from matched_components_at_the_clause_cutoff import maximum_matching


def active_graph(source):
    graph = nx.Graph()
    for low, ((a, p), (b, q)) in source.ends.items():
        if a == b or graph.has_edge(a, b):
            raise ValueError("expected a simple active high graph")
        graph.add_edge(a, b, low=low, ports={a: p, b: q})
    if not graph or not nx.is_connected(graph) or set(dict(graph.degree()).values()) != {3}:
        raise ValueError("expected one connected cubic active graph")
    return graph


@dataclass
class SeparatorCertificate:
    # Each path is a low edge joining one fork high to one three-choice high.
    paths: tuple
    cut: tuple
    disjoint_neighborhoods: bool


def terminal_paths(clauses):
    source = BinaryLowSource(Counter(clauses))
    graph = active_graph(source)
    triples = tuple(sorted(source.ternary))
    forks = set(source.forks)
    if not triples or set(graph) != set(triples) | forks:
        raise ValueError("expected only forks and three-choice active highs")
    choices = {v: tuple(sorted(w for w in graph[v] if w in forks)) for v in triples}
    matched, _ = maximum_matching(triples, choices)
    if len(matched) != len(triples):
        raise ValueError("the direct terminal paths do not certify the three-choice cut")
    paths = tuple((matched[v], graph[matched[v]][v]["low"], v) for v in triples)
    disjoint = all(len(nbrs) == 3 for nbrs in choices.values()) and len(
        {w for nbrs in choices.values() for w in nbrs}) == 3*len(triples)
    return SeparatorCertificate(paths, triples, disjoint)


def shore_matching_word(clauses):
    """Try both shores. The matched end serves one port, the other end its other two."""
    source = BinaryLowSource(Counter(clauses))
    try:
        graph = active_graph(source)
        color = nx.bipartite.color(graph)
    except (ValueError, nx.NetworkXError):
        return None
    for bank in (0, 1):
        singles = tuple(sorted(v for v in graph if color[v] == bank))
        choices = {}
        for v in singles:
            choices[v] = []
            for w, edge in sorted(graph[v].items()):
                one = edge["ports"][v]
                two = 7 ^ edge["ports"][w]
                if one in source.highs[v].witnesses and two in source.highs[w].witnesses:
                    choices[v].append(w)
        matched, _ = maximum_matching(singles, choices)
        if len(matched) == len(singles):
            demands = {}
            for v, w in matched.items():
                ports = graph[v][w]["ports"]
                demands[v], demands[w] = ports[v], 7 ^ ports[w]
            word = source.fill(demands)
            if source.cost(word):
                raise ArithmeticError("shore matching failed an original signed clause")
            return word
    return None


def shore_or_matching_word(clauses):
    """Retain the original signed matching candidate when neither shore qualifies."""
    word = shore_matching_word(clauses)
    if word is not None:
        return word
    return BinaryLowSource(Counter(clauses)).fit().word
