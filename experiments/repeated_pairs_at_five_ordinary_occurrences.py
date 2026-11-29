"""Construct signed ordinary words from cancelled packets, matched pairs and local triangles."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

import networkx as nx

from gaussian_witnesses_on_signed_ordinary_triples import loss
from prefix_forest_repair import augment
from protected_literal_witness import source_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


@dataclass
class Candidate:
    raw: dict
    failures: int
    expected: Fraction
    method: str


def packet_split(rows):
    """Turn opposite cubic signs on one scope into binary OR or ternary NAE units."""
    scopes = defaultdict(lambda: ([], []))
    for row in rows:
        row = tuple(sorted(row, key=abs))
        scope = tuple(map(abs, row))
        scopes[scope][sum(v < 0 for v in row) % 2].append(row)
    units, residual = [], []
    for left, right in scopes.values():
        while left and right:
            a, b = left.pop(), right.pop()
            common = tuple(x for x, y in zip(a, b) if x == y)
            units.append(common or a)
        residual.extend(left + right)
    return units, residual


def signed_pair_graph(rows):
    graph = nx.Graph()
    coefficients = Counter()
    for row in rows:
        graph.add_nodes_from(map(abs, row))
        for u, v in combinations(row, 2):
            edge = tuple(sorted((abs(u), abs(v))))
            coefficients[edge] += 1 if (u > 0) == (v > 0) else -1
    for (u, v), value in coefficients.items():
        if value:
            graph.add_edge(u, v, weight=abs(value), parity=int(value > 0))
    return graph


def orient_roots(rows, frames, method):
    """Derandomize the original loss when each unpinned component has one fair flip."""
    prices = []
    by_root = defaultdict(list)
    for row in rows:
        required = {}
        for literal in row:
            root, offset = frames[abs(literal)]
            bit = int(literal < 0) ^ offset
            if (root is None and bit) or (root in required and required[root] != bit):
                break
            if root is not None:
                required[root] = bit
        else:
            price = Fraction(1, 2**len(required))
            index = len(prices)
            prices.append(price)
            for root, bit in required.items():
                by_root[root].append((index, bit))
    initial = sum(prices, Fraction())
    flips = {}
    for root, terms in by_root.items():
        change = sum(prices[j] if bit == 0 else -prices[j] for j, bit in terms)
        value = int(change > 0)
        flips[root] = value
        for index, bit in terms:
            prices[index] *= 2 if bit == value else 0
    word = {site: offset ^ flips.get(root, 0) for site, (root, offset) in frames.items()}
    actual = loss(rows, word)
    if actual != sum(prices) or actual > initial:
        raise ArithmeticError("orientation did not attain its conditional loss bound")
    return Candidate(word, actual, initial, method)


def packet_word(rows):
    """Protect all paired units at degree five and price the exact residual expectation."""
    rows = source_rows(rows)
    sites = Counter(abs(v) for row in rows for v in row)
    if max(sites.values()) > 5:
        raise ValueError("packet degree bound requires at most five occurrences")
    units, residual = packet_split(rows)
    options = {}
    incidence = nx.Graph()
    for j, unit in enumerate(units):
        options[j] = [(abs(u), abs(v), int((u > 0) == (v > 0))) for u, v in combinations(unit, 2)]
        incidence.add_edges_from((abs(v), ("row", j)) for v in unit)
    forest = nx.Graph()
    forest.add_nodes_from(sites)
    pins = {}
    for component in nx.connected_components(incidence):
        indices = sorted(node[1] for node in component if isinstance(node, tuple))
        variables = sorted(node for node in component if isinstance(node, int))
        if all(len(units[j]) == 2 for j in indices) and len(variables) == len(indices):
            if sum(options[j][0][2] for j in indices) % 2 == 0:
                indices.pop()  # The last opposition follows around the cycle.
            else:
                signed = defaultdict(list)
                for j in indices:
                    for lit in units[j]:
                        signed[abs(lit)].append((lit, j))
                pivot = next(v for v in variables if signed[v][0][0] == signed[v][1][0])
                pins[pivot] = int(signed[pivot][0][0] > 0)
                indices = [j for j in indices if pivot not in map(abs, units[j])]
        chosen = {}
        for j in indices:
            if not augment(options, chosen, j):
                raise ArithmeticError("degree-two units failed the forest rank condition")
        for u, v, parity in chosen.values():
            forest.add_edge(u, v, parity=parity)
    frames = {}
    for component in nx.connected_components(forest):
        root = min(component)
        if root in pins:
            if len(component) != 1:
                raise ArithmeticError("a pinned cycle site still has a forest edge")
            frames[root] = None, pins[root]
            continue
        frames[root] = root, 0
        for u, v in nx.bfs_edges(forest, root):
            frames[v] = root, frames[u][1] ^ forest[u][v]["parity"]
    answer = orient_roots(rows, frames, "opposite cubic signs")
    fully_pinned = sum(all(abs(v) in pins for v in row) for row in residual)
    if (2 * answer.expected > len(residual) + fully_pinned
            or 3 * fully_pinned > len(pins)
            or answer.failures != loss(residual, answer.raw)):
        raise ArithmeticError("paired-unit certificate failed on its original rows")
    return answer


def matching_word(rows):
    """Orient a maximum-weight matching of the sign-aggregated pair graph."""
    rows = source_rows(rows)
    graph = signed_pair_graph(rows)
    frames = {v: (v, 0) for v in graph}
    weight = 0
    for u, v in nx.max_weight_matching(graph):
        frames[v] = u, graph[u][v]["parity"]
        weight += graph[u][v]["weight"]
    answer = orient_roots(rows, frames, "sign-aggregated pair matching")
    if answer.expected != Fraction(len(rows) - weight, 8):
        raise ArithmeticError("matched signs disagree with the literal expectation")
    return answer


def triangle_ownership(rows):
    multiplicity = Counter(abs(v) for row in rows for v in row)
    core = [row for row in rows if all(multiplicity[abs(v)] > 1 for v in row)]
    leaves = [row for row in rows if any(multiplicity[abs(v)] == 1 for v in row)]
    pairs = Counter(p for row in core for p in combinations(sorted(map(abs, row)), 2))
    blocks = {}
    owner = {}
    for row in core:
        scope = tuple(sorted(map(abs, row)))
        if all(pairs[p] > 1 for p in combinations(scope, 2)):
            if scope in blocks:
                continue
            if any(v in owner for v in scope):
                return None
            blocks[scope] = []
            owner.update({v: scope for v in scope})
    for row in core:
        votes = Counter(owner[abs(v)] for v in row if abs(v) in owner)
        if not votes:
            return None
        block, count = votes.most_common(1)[0]
        if count < 2:
            return None
        blocks[block].append(row)
    return blocks, leaves, owner


def triangle_word(rows):
    """Find disjoint central triples and check an actual local assignment for each."""
    rows = source_rows(rows)
    partition = triangle_ownership(rows)
    if partition is None:
        return None
    blocks, leaves, _ = partition
    multiplicity = Counter(abs(v) for row in rows for v in row)
    word = {v: 0 for v in multiplicity}
    for block, owned in blocks.items():
        restrictions = [tuple(v for v in row if abs(v) in block) for row in owned]
        for bits in product(range(2), repeat=3):
            word.update(zip(block, bits))
            if loss(restrictions, word) == 0:
                break
        else:
            return None
    for row in leaves:
        leaf = next(v for v in row if multiplicity[abs(v)] == 1)
        word[abs(leaf)] = int(leaf > 0)
    if loss(rows, word):
        raise ArithmeticError("local triangle witnesses failed on an original row")
    return Candidate(word, 0, Fraction(), "local triangle witnesses")


def local_classes(block, central, outgoing):
    """Price each antipodal orientation in quarters of one expected original failure."""
    choices = []
    for suffix in product(range(2), repeat=2):
        values = dict(zip(block, (0, *suffix)))
        central_count = 0
        active = {}
        for row in central:
            colors = {values[abs(v)] ^ (v < 0) for v in row}
            central_count += len(colors) == 1
        for neighbor, (local, _) in outgoing.items():
            u, v = local
            bit = values[abs(u)] ^ (u < 0)
            if bit == values[abs(v)] ^ (v < 0):
                active[neighbor] = bit
        choices.append((2 * central_count + len(active), values, active))
    best = min(price for price, _, _ in choices)
    return [entry for entry in choices if entry[0] == best]


def coupled_triangle_word(rows):
    """Couple the local choices on a matching of the recognized cubic graph."""
    rows = source_rows(rows)
    partition = triangle_ownership(rows)
    if partition is None:
        return None
    blocks, leaves, owner = partition
    if leaves or not blocks:
        return None
    graph = nx.Graph()
    outgoing, choices = {}, {}
    for block, owned in blocks.items():
        central, sides = [], {}
        for row in owned:
            local = tuple(v for v in row if abs(v) in block)
            if len(local) == 3:
                central.append(row)
                continue
            remote = next(v for v in row if abs(v) not in block)
            neighbor = owner.get(abs(remote))
            if neighbor is None or neighbor in sides:
                return None
            sides[neighbor] = local, remote
        local_pairs = {frozenset(map(abs, local)) for local, _ in sides.values()}
        if len(central) != 2 or len(sides) != 3 or len(local_pairs) != 3:
            return None
        outgoing[block] = sides
        choices[block] = local_classes(block, central, sides)
        graph.add_edges_from((block, neighbor) for neighbor in sides)
    if any(block not in outgoing[neighbor] for block in blocks for neighbor in outgoing[block]):
        return None

    selected = {u: options[0] for u, options in choices.items()}
    groups = {u: (u, 0) for u in blocks}
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    savings = 0
    for u, v in matching:
        if selected[u][0] != 2:
            u, v = v, u
        if selected[u][0] != 2:  # Both cells already cost at most one quarter.
            continue
        partner_active = u in selected[v][2]
        selected[u] = next(choice for choice in choices[u] if (v in choice[2]) != partner_active)
        sender, receiver = (v, u) if partner_active else (u, v)
        remote = outgoing[sender][receiver][1]
        receiver_bit = selected[receiver][1][abs(remote)] ^ (remote < 0)
        parity = 1 ^ selected[sender][2][receiver] ^ receiver_bit
        groups[v] = u, parity
        savings += 1
    frames = {site: (groups[u][0], bit ^ groups[u][1])
              for u, (_, local, _) in selected.items() for site, bit in local.items()}
    answer = orient_roots(rows, frames, "coupled triangle orientations")
    expected = Fraction(sum(choice[0] for choice in selected.values()) - savings, 4)
    if answer.expected != expected or 4 * expected > 2 * len(blocks) - len(matching):
        raise ArithmeticError("crossing-row coupling disagrees with the original clauses")
    return answer


def small_component_word(rows, max_sites):
    """Minimize the reduced literal loss on every component fitting the size limit."""
    rows = source_rows(rows)
    units, residual = packet_split(rows)
    factors = [(row, len(row) == 3) for row in units] + [(row, False) for row in residual]
    graph = nx.Graph()
    graph.add_nodes_from(abs(v) for row in rows for v in row)
    for row, _ in factors:
        graph.add_edges_from(combinations(map(abs, row), 2))
    parts = list(nx.connected_components(graph))
    if any(len(part) > max_sites for part in parts):
        return None
    groups = defaultdict(list)
    owner = {v: min(part) for part in parts for v in part}
    for row, nae in factors:
        groups[owner[abs(row[0])]].append((row, nae))
    word, total = {}, 0
    for part in parts:
        sites = sorted(part)
        best = None
        for bits in product(range(2), repeat=len(sites)):
            local = dict(zip(sites, bits))
            value = 0
            for row, nae in groups[sites[0]]:
                truth = [local[abs(v)] == (v > 0) for v in row]
                value += not any(truth) or (nae and all(truth))
            if best is None or value < best[0]:
                best = value, local
                if value == 0:
                    break
        score, local = best
        word.update(local)
        total += score
    if loss(rows, word) != total:
        raise ArithmeticError("reduced optimum changed on the original rows")
    return Candidate(word, total, Fraction(total), "exact reduced components")


def construct(rows):
    rows = source_rows(rows)
    local = triangle_word(rows)
    if local is not None:
        return local
    coupled = coupled_triangle_word(rows)
    if coupled is not None:
        return coupled
    exact = small_component_word(rows, max(12, len(rows).bit_length()))
    if exact is not None:
        return exact
    matched = matching_word(rows)
    degree = Counter(abs(v) for row in rows for v in row)
    if max(degree.values()) > 5:
        return matched
    return min((packet_word(rows), matched), key=lambda answer: answer.failures)


def construct_printed(printed):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    answer = construct(source)
    return _physical_word(printed, source, decorated, mapping, answer.raw, answer.failures), answer
