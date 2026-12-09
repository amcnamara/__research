"""Read three indexed copies of a cubic graph in projected matching components."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import component_edges
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries
from rainbow_matchings_in_the_compact_sat_source import buckets
from three_shore_sat_matching_by_independent_color_parities import MatchingDecision, covered_shores


@dataclass(frozen=True)
class Choice:
    ends: tuple
    lift: frozenset


def theta_paths(triples, part, left, right):
    """Return each three-edge path from its left hub to its right hub."""
    groups = [buckets(triples, part, s) for s in (left, right)]
    if any(sorted(map(len,g.values())) != [2,2,2,3] for g in groups):
        return None
    a, b = [next(v for v,es in g.items() if len(es) == 3) for g in groups]
    paths = []
    for first in groups[0][a]:
        interior = groups[1][triples[first][right]]
        if len(interior) != 2:
            return None
        middle = next(e for e in interior if e != first)
        other = groups[0][triples[middle][left]]
        if len(other) != 2:
            return None
        last = next(e for e in other if e != middle)
        if triples[last][right] != b:
            return None
        paths.append((first, middle, last))
    return paths if {e for path in paths for e in path} == part else None


def public_components(triples, left, right):
    """Recover each connected public graph, including its actual private lifts."""
    third = 3-left-right
    parts = component_edges(triples, range(len(triples)), left, right)
    private, cells = {}, []
    for part in parts:
        if len(part) == 3:
            if len({(triples[e][left], triples[e][right]) for e in part}) != 1:
                return None
            by_color = {triples[e][third]: e for e in part}
            key = frozenset(by_color)
            if len(key) != 3 or key in private:
                return None
            private[key] = by_color
        elif len(part) == 9:
            paths = theta_paths(triples, part, left, right)
            if paths is None:
                return None
            cells.append(paths)
        else:
            return None
    if not cells or len(cells) != len(private):
        return None
    private_names = set().union(*private)
    if len(private_names) != 3*len(cells):
        return None
    graph = nx.MultiGraph()
    for label, paths in enumerate(cells):
        middles = {m for _,m,_ in paths}
        bank = private.pop(frozenset(triples[m][third] for m in middles), None)
        if bank is None:
            return None
        for f,m,last in paths:
            u, v = triples[f][third], triples[last][third]
            if u == v or u in private_names or v in private_names:
                return None
            lift = (middles - {m}) | {f, last, bank[triples[m][third]]}
            graph.add_edge(u, v, label=label, choice=Choice((u, v), frozenset(lift)))
    if any(d != 3 for _,d in graph.degree()):
        return None

    components = []
    for vertices in nx.connected_components(graph):
        copy = graph.subgraph(vertices)
        choices = {data["label"]: data["choice"] for _,_,data in copy.edges(data=True)}
        if len(choices) != copy.number_of_edges():
            return None
        stars = Counter(frozenset(label for _,_,label in copy.edges(v,data="label")) for v in copy)
        components.append((stars,choices))
    return components


def graph_copies(triples, left, right, *, require_alignment=True):
    """Each connected group returns three graphs indexed by the same actual theta cells."""
    components = public_components(triples, left, right)
    if components is None:
        return None
    groups = defaultdict(list)
    for stars, choices in components:
        groups[frozenset(choices)].append((stars,choices))
    result = []
    for copies in groups.values():
        if len(copies) != 3 or (require_alignment and any(stars != copies[0][0] for stars,_ in copies)):
            return None
        result.append(tuple(choices for _,choices in copies))
    return result


def paint_bipartite(copy):
    graph = nx.MultiGraph()
    for label, mode in copy.items():
        graph.add_edge(*mode.ends, key=label, name=label)
    if not nx.is_bipartite(graph):
        return None
    colors = []
    for _ in range(3):
        matching = matching_queries(graph)({})
        if matching is None:
            raise AssertionError("a regular bipartite graph has a perfect matching")
        colors.append(matching)
        graph.remove_edges_from([(*copy[label].ends,label) for label in matching])
    return colors


def paint_one_factor(copy):
    """A first perfect matching followed by alternating colors on every remaining cycle."""
    graph = nx.MultiGraph()
    for label, mode in copy.items():
        graph.add_edge(*mode.ends, key=label, name=label)
    first = matching_queries(graph)({})
    if first is None:
        return None
    graph.remove_edges_from([(*copy[label].ends,label) for label in first])
    colors = [first, set(), set()]
    for vertices in list(nx.connected_components(graph)):
        v = min(vertices)
        side = 1
        while graph.degree(v):
            _, w, label = min(graph.edges(v, keys=True))
            colors[side].add(label)
            graph.remove_edge(v,w,key=label)
            v, side = w, 3-side
    return colors


def cheapest_layer_choices(copies):
    """Try the three graph colorings with all six assignments to the actual copies."""
    best = None
    trials = 0
    for seed in copies:
        colors = paint_bipartite(seed)
        if colors is None:
            colors = paint_one_factor(seed)
            if colors is None:
                continue
        for assignment in permutations(colors):
            trials += 1
            modes = [copy[label] for copy,labels in zip(copies,assignment,strict=True) for label in labels]
            counts = Counter(v for mode in modes for v in mode.ends)
            # A cubic edge coloring requests as many public endpoints as there are public names.
            distance = 2*sum(n-1 for n in counts.values())
            selected = set().union(*(mode.lift for mode in modes))
            if best is None or distance < best[0]:
                best = distance, selected
    return (*best, trials) if best is not None else None


def layer_matching_candidate(q, triples):
    """Try all bipartite layer decompositions and all palettes on these numbered triples."""
    if not covered_shores(q, triples):
        return MatchingDecision("infeasible", None, 0, 0, ())
    best = None
    for left, right in combinations(range(3), 2):
        groups = graph_copies(triples, left, right, require_alignment=False)
        if groups is None:
            continue
        choices = [cheapest_layer_choices(copies) for copies in groups]
        if any(candidate is None for candidate in choices):
            continue
        distance = sum(value for value,_,_ in choices)
        selected = set().union(*(picked for _,picked,_ in choices))
        trials = sum(n for _,_,n in choices)
        actual = 0
        for s in range(3):
            counts = Counter(triples[e][s] for e in selected)
            actual += sum(abs(counts[v]-1) for v in range(q))
        if actual != distance:
            raise AssertionError("the three recovered layers priced a different selection")
        if best is None or distance < best[0]:
            status = "perfect" if distance == 0 else "candidate"
            best = distance, MatchingDecision(status, selected, 2, trials, (left,right))
    return best[1] if best is not None else MatchingDecision("unrecognized", None, 0, 0, ())


def round_private_choices(triples, groups, third, selected):
    """Return one genuine choice per graph edge from an arbitrary selected subfamily."""
    result = set()
    for copies in groups:
        for label in copies[0]:
            modes = [copy[label] for copy in copies]
            public = {v for mode in modes for v in mode.ends}
            tokens = {e for mode in modes for e in mode.lift if triples[e][third] in public}
            boundary = tokens & selected
            choice = min(modes, key=lambda mode: len(boundary ^ (tokens & mode.lift)))
            result.update(choice.lift)
    return result


def edge_coloring_matching(q, triples):
    """Construct from numbered triples. General nonbipartite graphs may require new input."""
    if not covered_shores(q, triples):
        return MatchingDecision("infeasible", None, 0, 0, ())
    recognized = False
    for left, right in combinations(range(3), 2):
        groups = graph_copies(triples, left, right)
        if groups is None:
            continue
        recognized = True
        selected = set()
        for copies in groups:
            colors = paint_bipartite(copies[0])
            if colors is None:
                break
            for copy, labels in zip(copies, colors, strict=True):
                for label in labels:
                    selected.update(copy[label].lift)
        else:
            names = set(range(q))
            if len(selected) != q or any({triples[e][s] for e in selected} != names for s in range(3)):
                raise AssertionError("a colored lift disagrees with a recovered element")
            return MatchingDecision("perfect", selected, 2, 3*len(groups), (left,right))
    status = "nonbipartite" if recognized else "unrecognized"
    return MatchingDecision(status, None, 0, 0, ())
