"""Recover a weighted old star formula and lift its Boolean words to the received names."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product

from exterior_pair_waves_before_pivot_repair import role_rows
from minimizing_planar_fano_bands import Factor, eliminate
from reconstructing_pauli_factors_from_received_row_planes import cheapest_pivots, factors
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_named_pauli_clause_measurements import ordinary_loss, symplectic
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def edge_counts(groups):
    edges = defaultdict(Counter)
    for rows in groups.values():
        for _, a, b in rows:
            i, j = abs(a), abs(b)
            sign = 1 if (a < 0) == (b < 0) else -1
            edges[i][j] += sign
            edges[j][i] += sign
    return edges


def compatible(a, b):
    return all(x != y and x and y and not symplectic(x, y, 2) for x, y in zip(a, b))


def common_slices(groups, axes):
    edges = edge_counts(groups)
    slices = defaultdict(list)
    for v in edges:
        slices[axes[v]].append(v)
    first = min(slices)

    def neighbors(v, direction):
        return frozenset(w for w in edges[v] if axes[w] == direction)

    def partner(a):
        return next((b for b in slices if compatible(first, b) and compatible(a, b)), None)

    ref_partner = partner(first)
    if ref_partner is None:
        raise ValueError("missing a common partner direction")
    references = {}
    for v in sorted(slices[first]):
        references.setdefault(neighbors(v, ref_partner), v)
    signed_class = {}
    for a, sites in slices.items():
        b = partner(a)
        if b is None:
            raise ValueError("missing a common partner direction")
        by_neighbors = {neighbors(v, b): v for v in references.values()}
        if len(by_neighbors) != len(references):
            raise ValueError("the partner direction merges distinct reference groups")
        for v in sites:
            common = neighbors(v, b)
            root = by_neighbors.get(common)
            if root is None:
                raise ValueError("nonuniform neighborhoods on the two direction slices")
            alignments = set()
            for w in common:
                left, right = edges[v][w], edges[root][w]
                if abs(left) != abs(right):
                    raise ValueError("unequal magnitudes in a signed marginal")
                if left:
                    alignments.add((left < 0) != (right < 0))
            if len(alignments) != 1:
                raise ValueError("the signed pair counts do not fix a consistent relative gauge")
            signed_class[v] = -root if alignments.pop() else root
    return signed_class


def potentials(edges, values=None):
    """Extend prescribed binary values over graph edges labeled by their required XOR."""
    bits = {} if values is None else dict(values)
    visited = set()
    for root in (*bits, *edges):
        if root in visited:
            continue
        bits.setdefault(root, 0)
        stack = [root]
        visited.add(root)
        while stack:
            u = stack.pop()
            for v, difference in edges.get(u, {}).items():
                value = bits[u] ^ difference
                if bits.setdefault(v, value) != value:
                    raise ValueError("inconsistent binary edge signs")
                if v not in visited:
                    visited.add(v)
                    stack.append(v)
    return bits


def matched_pairs(groups):
    """On a matched old exterior graph the two shores of each component give its old names."""
    edges = edge_counts(groups)
    gauge_edges = defaultdict(dict)
    partition = defaultdict(dict)
    for v, links in edges.items():
        for w, bias in links.items():
            if not bias:
                raise ValueError("a represented old pair has zero signed bias")
            gauge_edges[v][w] = int(bias < 0)
            partition[v][w] = 1
    colors = potentials(partition)
    signs = potentials(gauge_edges)
    signed_class = {}
    for root in edges:
        if root in signed_class:
            continue
        shores = [[], []]
        stack = [root]
        signed_class[root] = 0
        while stack:
            v = stack.pop()
            shores[colors[v]].append(v)
            for w in edges[v]:
                if w not in signed_class:
                    signed_class[w] = 0
                    stack.append(w)
        for shore in shores:
            reference = min(shore)
            for v in shore:
                signed_class[v] = -reference if signs[v] != signs[reference] else reference
    return signed_class


def private_markers(groups):
    degree = Counter(abs(x) for rows in groups.values() for _, a, b in rows for x in (a, b))
    minimum = min(degree.values())
    low = {v for v, count in degree.items() if count == minimum}
    relations = defaultdict(dict)
    core, marker = {}, {}
    for pivot, rows in groups.items():
        high = [abs(x) for _, a, b in rows for x in (a, b) if abs(x) not in low]
        if len(high) == 60:
            core[pivot] = rows
        elif len(high) == 1:
            marker[pivot] = rows
            for _, a, b in rows:
                if high[0] in (abs(a), abs(b)):
                    v, w = abs(a), abs(b)
                    sign = int((a < 0) != (b < 0))
                    if relations[v].setdefault(w, sign) != sign:
                        raise ValueError("inconsistent marker parity")
                    relations[w][v] = sign
        else:
            raise ValueError("expected one old site in every marker star")
    if not core or not marker:
        raise ValueError("missing a core or private star")
    bits = potentials(relations)
    signed_class = {}
    seen = set()
    for root in set(degree)-low:
        if root in seen:
            continue
        stack = [root]
        seen.add(root)
        while stack:
            v = stack.pop()
            if v not in low:
                signed_class[v] = -root if bits[v] != bits[root] else root
            for w in relations[v]:
                if w not in seen:
                    stack.append(w)
                    seen.add(w)
    return signed_class, core, marker


def star_signature(rows, signed_class):
    banks = [[], []]
    sites = set()
    for p, a, b in rows:
        x, y = (signed_class[abs(v)] * (-1 if v < 0 else 1) for v in (a, b))
        banks[int(p < 0)].append(tuple(sorted((x, y))))
        sites.update((abs(x), abs(y)))
    if len(sites) != 2*len(rows):
        raise ValueError("two exteriors of a projected star have merged")
    return tuple(sorted(tuple(sorted(rows)) for rows in banks))


def path_order(incidences):
    """Private pairs reveal each cell's pivot set. Shared pairs join successive sets."""
    all_sets = set(map(frozenset, incidences.values()))
    cells = [c for c in all_sets if not any(d < c for d in all_sets)]
    owner = {p: i for i, c in enumerate(cells) for p in c}
    if sum(map(len, cells)) != len(owner):
        return None
    internal = []
    junctions = defaultdict(list)
    links = [set() for _ in cells]
    for v, pivots in incidences.items():
        if not pivots <= owner.keys():
            return None
        touched = frozenset(owner[p] for p in pivots)
        if len(touched) == 1:
            internal.append(v)
        elif len(touched) == 2:
            left, right = touched
            junctions[touched].append(v)
            links[left].add(right)
            links[right].add(left)
        else:
            return None
    ends = [i for i, neighbors in enumerate(links) if len(neighbors) <= 1]
    if not ends or max(map(len, links)) > 2:
        return None
    order = internal
    previous, i = None, ends[0]
    for _ in cells:
        order.extend(sorted(cells[i]))
        onward = links[i]-{previous}
        if not onward:
            break
        j = onward.pop()
        order.extend(junctions[frozenset((i, j))])
        previous, i = i, j
    return order if len(order) == len(incidences)+len(owner) else None


@dataclass
class RecoveredStars:
    groups: dict
    signed_class: dict
    weights: Counter
    marker: dict

    def lift(self, old):
        word = {v: old[abs(x)] ^ (x < 0) for v, x in self.signed_class.items()}
        marker_edges = defaultdict(dict)
        for rows in self.marker.values():
            for _, a, b in rows:
                value = int((a < 0) == (b < 0))
                v, w = abs(a), abs(b)
                if marker_edges[v].setdefault(w, value) != value:
                    raise ValueError("two marker rows require opposite literal corrections")
                marker_edges[w][v] = value
        return cheapest_pivots(self.groups, potentials(marker_edges, word))

    def minimize(self, width_cap):
        first_pivot = max(abs(v) for v in self.signed_class.values())+1
        factors = []
        graph = defaultdict(set)
        incidences = defaultdict(set)
        for p, (star, weight) in enumerate(self.weights.items(), first_pivot):
            for side, pairs in enumerate(star):
                for a, b in pairs:
                    scope = (p, abs(a), abs(b))
                    incidences[abs(a)].add(p)
                    incidences[abs(b)].add(p)
                    false = (side, int(a < 0), int(b < 0))
                    factors.append(Factor(scope, {bits: weight*int(bits == false)
                                                  for bits in product((0, 1), repeat=3)}))
                    for x, y in combinations(scope, 2):
                        graph[x].add(y)
                        graph[y].add(x)
        def measured_order(candidate):
            work = {v: links.copy() for v, links in graph.items()}
            order = []
            while work:
                v = (min(work, key=lambda u: (len(work[u]), u)) if candidate is None
                     else candidate[len(order)])
                links = work.pop(v)
                if 1+len(links) > width_cap:
                    return None
                for w in links:
                    work[w].discard(v)
                    work[w].update(links-{w})
                order.append(v)
            return order

        candidate = path_order(incidences)
        order = measured_order(candidate) if candidate is not None else None
        if order is None:
            order = measured_order(None)
        if order is None:
            raise ValueError("the measured elimination width exceeds the requested cap")
        score, old, width = eliminate(factors, order)
        return score, self.lift(old), width


def recover(clauses, method="directions", axes=None):
    groups = role_rows(clauses)
    core, marker = groups, {}
    if method == "directions":
        if axes is None:
            axes, _ = factors(clauses, pivot_names=groups)
        signed_class = common_slices(groups, axes)
    elif method == "matching":
        signed_class = matched_pairs(groups)
    elif method == "markers":
        signed_class, core, marker = private_markers(groups)
    else:
        raise ValueError("unknown exterior recovery method")
    weights = Counter(star_signature(rows, signed_class) for rows in core.values())
    return RecoveredStars(groups, signed_class, weights, marker)


def native_minimum(printed, method="directions"):
    clauses, decorated, mapping = recover_printed_junctions(printed)
    source = recover(clauses, method)
    score, raw, width = source.minimize(len(clauses).bit_length()+2)
    if ordinary_loss(clauses, raw) != score:
        raise ArithmeticError("coherent backtrace changed the predicted old loss")
    return _physical_word(printed, clauses, decorated, mapping, raw, score), score, width
