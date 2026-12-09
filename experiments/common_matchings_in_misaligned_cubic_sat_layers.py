"""Recover two identical bipartite layers and solve their common labelled matching."""

from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import component_matching
from implication_pair_selection import solve_binary
from recovering_three_colored_cubic_graphs_from_sat_matching_profiles import public_components, round_private_choices
from three_shore_sat_matching_by_independent_color_parities import MatchingDecision, covered_shores, ranked_matching


def graph_of(copy):
    graph = nx.MultiGraph()
    for label, choice in copy.items():
        graph.add_edge(*choice.ends, key=label)
    return graph


def repeated_layers(triples, left, right):
    components = public_components(triples, left, right)
    if components is None:
        return None
    by_stars = defaultdict(list)
    for stars, choices in components:
        if not nx.is_bipartite(graph_of(choices)):
            return None
        by_stars[frozenset(stars.items())].append(choices)
    layers = [{}, {}, {}]
    for group in by_stars.values():
        if len(group) > 3:
            return None
        positions = (2,) if len(group) == 1 else range(len(group))
        for position, choices in zip(positions, group, strict=True):
            if layers[position].keys() & choices.keys():
                return None
            layers[position].update(choices)
    if not layers[0] or any(layer.keys() != layers[0].keys() for layer in layers):
        return None
    return layers


def vertex_stars(copy):
    incident = defaultdict(set)
    for label, choice in copy.items():
        for v in choice.ends:
            incident[v].add(label)
    return {v:frozenset(edges) for v, edges in incident.items()}


def independent_labels(first, last):
    links = nx.Graph()
    for layer in (first, last):
        for star in vertex_stars(layer).values():
            a, b, c = sorted(star)
            links.add_edges_from(((a,b),(a,c)))
    return nx.connected_components(links)


def common_shore(first, last):
    """An exact cover by common labelled stars is a unit/binary instance."""
    stars = [vertex_stars(layer) for layer in (first, last)]
    shared = sorted(set(stars[0].values()) & set(stars[1].values()), key=lambda s: sorted(s))
    ids = {star:i+1 for i, star in enumerate(shared)}
    potential = defaultdict(list)
    for star in shared:
        for label in star:
            potential[label].append(ids[star])
    clauses = []
    for label in first:
        options = potential[label]
        if not options:
            return None
        if len(options) == 1:
            clauses.append((options[0], options[0]))
        else:
            a, b = options
            clauses.extend(((a,b),(-a,-b)))
    true = solve_binary(len(ids), clauses)
    if true is None:
        return None
    selected = {shared[i-1] for i in true}
    rows = []
    labels = sorted(first)
    for label in labels:
        other_ends = []
        for layer, lookup in zip((first,last), stars, strict=True):
            u, v = sorted(layer[label].ends)
            # Both endpoints can have the same star only on an isolated triple of parallels.
            if lookup[u] not in selected:
                u, v = v, u
            other_ends.append(v)
            assert lookup[u] in selected
        rows.append((next(i for i in potential[label] if i in true), *other_ends))
    names = [{v:i for i,v in enumerate(sorted({r[s] for r in rows}))} for s in range(3)]
    if any(3*len(side) != len(labels) for side in names):
        raise AssertionError("a selected common shore did not recover three equal partitions")
    return labels, [tuple(names[s][v] for s,v in enumerate(row)) for row in rows]


def balanced_residual(first, blue):
    """Split the residual equitably at every vertex of the repeated bipartite layer."""
    graph = graph_of(first)
    sides = nx.bipartite.color(graph)
    graph.remove_edges_from([(*first[e].ends,e) for e in blue])
    dummy = max(graph) + 1
    mark = -1
    for v in list(graph):
        if graph.degree(v) % 2:
            graph.add_edge(v, dummy + 1 - sides[v], key=mark)
            mark -= 1
    if dummy in graph and graph.degree(dummy) % 2:
        graph.add_edge(dummy, dummy+1, key=mark)
    red, green = set(), set()
    for vertices in nx.connected_components(graph):
        part = graph.subgraph(vertices)
        if not part.number_of_edges():
            continue
        for i, (_,_,label) in enumerate(nx.eulerian_circuit(part, keys=True)):
            if label >= 0:
                (red, green)[i%2].add(label)
    return red, green


def prices(first, last, blue):
    """Minimum faulty-element count and absolute deviation at the fixed third-layer choice."""
    def read(layer):
        counts = Counter(v for e in blue for v in layer[e].ends)
        return [counts[v] for v in vertex_stars(layer)]
    a, b = read(first), read(last)
    red_green = sum(abs(degree-1) for degree in a)
    return red_green+sum(d != 1 for d in b), red_green+sum(abs(d-1) for d in b)


def small_matching(first, last):
    """Enumerate the blue labels. Resolve weak ties by the attained number of faults."""
    labels = sorted(first)
    best = None
    trials = 0
    for size in range(len(labels)+1):
        for choice in combinations(labels, size):
            trials += 1
            faults, deviation = prices(first, last, choice)
            if best is None or (deviation, faults) < best[0]:
                best = (deviation, faults), set(choice)
            if not deviation:
                return set(choice), "perfect", trials
    return best[1], "minimum deviation", trials


def weak_blue(first, last, shared):
    """Choose one label per fixed-shore vertex by conditional expected empty stars."""
    if shared is not None:
        names, rows = shared
        source = {e:row[0] for e,row in zip(names,rows,strict=True)}
        endpoints = {e:((1,y),(2,z)) for e,(_,y,z) in zip(names,rows,strict=True)}
    else:
        sides = nx.bipartite.color(graph_of(first))
        source, endpoints = {}, {}
        for e, choice in first.items():
            u, v = choice.ends
            if sides[u]:
                u, v = v, u
            source[e] = u
            endpoints[e] = ((0,v), *((1,w) for w in last[e].ends))
    options, targets = defaultdict(list), defaultdict(set)
    for label, group in source.items():
        options[group].append(label)
        for vertex in endpoints[label]:
            targets[vertex].add(label)
    occurrences = {v:Counter(source[e] for e in edges) for v,edges in targets.items()}
    fixed = {}
    def miss(v):
        numerator = 27
        for group, count in occurrences[v].items():
            if group not in fixed:
                numerator = numerator*(3-count)//3
            elif fixed[group] in targets[v]:
                return 0
        return numerator
    for group, labels in sorted(options.items()):
        touched = {v for e in labels for v in endpoints[e]}
        results = []
        for label in labels:
            fixed[group] = label
            results.append((sum(miss(v) for v in touched),label))
        fixed[group] = min(results)[1]
    return set(fixed.values())


def solve_label_group(first, last, shared, cap, allow_weak, weak_only):
    trials = rank = 0
    if not weak_only:
        if len(first) <= cap:
            blue, status, trials = small_matching(first,last)
            if status != "perfect" and not allow_weak:
                return None, "infeasible", "subsets", trials, rank
            return blue, status, "subsets", trials, rank
        status = "component cap"
        if shared is not None:
            names, rows = shared
            n = len(names)//3
            for solver in (component_matching,ranked_matching):
                decision = solver(n,rows)
                trials += decision.trials
                rank, status = decision.rank, decision.status
                if decision.selection is not None:
                    return {names[i] for i in decision.selection}, "perfect", "shared shore", trials, rank
                if status == "infeasible":
                    break
        if not allow_weak:
            return None, status, "unresolved" if status != "infeasible" else "shared shore", trials, rank
    blue = weak_blue(first,last,shared)
    status = "conditional mean" if prices(first,last,blue)[1] else "perfect"
    return blue, status, "conditional mean", trials, rank


def common_layer_matching(q, triples, *, allow_weak=False, record=None, weak_only=False):
    if not covered_shores(q, triples):
        return MatchingDecision("infeasible", None, 0, 0, ())
    for pair in combinations(range(3),2):
        layers = repeated_layers(triples, *pair)
        if layers is None:
            continue
        selected, trials, rank = set(), 0, 0
        statuses = set()
        for labels in independent_labels(layers[0], layers[2]):
            first, last = ({e:layer[e] for e in labels} for layer in (layers[0], layers[2]))
            shared = common_shore(first,last)
            blue, status, method, checked, local_rank = solve_label_group(
                first,last,shared,8+len(layers[0]).bit_length(),allow_weak,weak_only)
            statuses.add(status)
            rank = max(rank,local_rank)
            trials += checked
            if blue is None:
                return MatchingDecision(status, None, rank, trials, pair)
            if record is not None:
                record.append((len(labels), shared is not None, method, prices(first,last,blue)))
            red, green = balanced_residual(first, blue)
            for layer, edges in zip(layers,(red,green,blue),strict=True):
                for e in edges:
                    selected.update(layer[e].lift)
        status = "conditional mean" if "conditional mean" in statuses else (
            "minimum deviation" if "minimum deviation" in statuses else "perfect")
        if status == "perfect" and (len(selected) != q or
                any(len({triples[e][s] for e in selected}) != q for s in range(3))):
            raise AssertionError("the common matching failed its original numbered elements")
        return MatchingDecision(status, selected, rank, trials, pair)
    return MatchingDecision("unrecognized", None, 0, 0, ())


def pack_shared_rows(labels, rows, blue):
    """Fix one choice per common-shore star and delete repetitions on the other two shores."""
    by_x = defaultdict(list)
    for label, (x,_,_) in zip(labels, rows, strict=True):
        by_x[x].append(label)
    chosen = {min((e for e in options if e in blue), default=options[0])
              for options in by_x.values()}
    packed, used_y, used_z = set(), set(), set()
    for label, (_,y,z) in zip(labels, rows, strict=True):
        if label in chosen and y not in used_y and z not in used_z:
            packed.add(label)
            used_y.add(y)
            used_z.add(z)
    return packed


def packing_from_selection(q, triples, selected):
    """Return the recovered triples of the shared-shore source and its actual packed cells."""
    if not covered_shores(q,triples):
        return None
    for pair in combinations(range(3),2):
        layers = repeated_layers(triples,*pair)
        if layers is None:
            continue
        rounded = round_private_choices(triples,[layers],3-sum(pair),selected)
        blue = {e for e,choice in layers[2].items() if choice.lift <= rounded}
        rows, cells, packed = {}, {}, set()
        for labels in independent_labels(layers[0],layers[2]):
            first, last = ({e:layer[e] for e in labels} for layer in (layers[0],layers[2]))
            chart = common_shore(first,last)
            if chart is None:
                break
            ordered, old_rows = chart
            kept = pack_shared_rows(ordered,old_rows,blue)
            offset = len(rows)//3
            for e, row in zip(ordered, old_rows, strict=True):
                rows[e] = tuple(offset+v for v in row)
                cells[e] = frozenset().union(*(layer[e].lift for layer in layers))
            packed.update(kept)
        else:
            if any(len({rows[e][s] for e in packed}) != len(packed) for s in range(3)):
                raise AssertionError("packed labels collide at a recovered original element")
            return rows, cells, packed
    return None


def packing_from_chart(chart, selected):
    """Identify each returned label by its twelve actual matching triples in the signed inverse."""
    names = sorted(selected)
    if set(names) != {v for incident in chart.scopes.values() for v in incident}:
        raise ValueError("expected a bit at every recovered matching triple")
    by_name = {v:[None]*3 for v in names}
    sizes = []
    for s in range(3):
        elements = sorted(e for e in chart.scopes if chart.shores[e] == s)
        sizes.append(len(elements))
        for i,e in enumerate(elements):
            for v in chart.scopes[e]:
                by_name[v][s] = i
    if len(set(sizes)) != 1:
        return None
    out = packing_from_selection(sizes[0], [by_name[v] for v in names],
                                 {i for i,v in enumerate(names) if selected[v]})
    if out is None:
        return None
    rows, cells, packed = out
    return rows, {e:frozenset(names[i] for i in cell) for e,cell in cells.items()}, packed
