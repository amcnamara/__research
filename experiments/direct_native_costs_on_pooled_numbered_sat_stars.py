"""Fit common pivot values to the actual pair of complementary native SAT words."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt

import networkx as nx

from connected_piece_fits_on_branching_numbered_sat_quotients import connected_sets, neighbors_and_rows
from fractional_pieces_on_contaminated_numbered_sat_quotients import fractional_packing, first_hit_partition
from implication_pair_selection import solve_binary
from measured_cuts_on_the_numbered_folded_sat_quotient import light_ball
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from weak_starts_from_the_signed_pivot_pair_quotient import minimum_block


def ordered_star_signature(star, coordinates):
    """Transport the actual positive and negative pivot banks in their printed order."""
    banks = [[], []]
    touched = set()
    pivot_name = None
    for pivot, x, y in star:
        if any(type(value) is not int or value == 0 for value in (pivot, x, y)):
            raise ValueError("expected nonzero signed integer literals")
        if pivot_name is None:
            pivot_name = abs(pivot)
        if abs(pivot) != pivot_name:
            raise ValueError("mixed physical pivots in a star")
        a, px = coordinates[abs(x)]
        b, py = coordinates[abs(y)]
        if px not in (0, 1) or py not in (0, 1):
            raise ValueError("expected binary exterior gauges")
        if a <= 0 or b <= 0 or a == b or a in touched or b in touched:
            raise ValueError("expected distinct exterior types within a star")
        touched.update((a, b))
        bad = (x < 0) ^ (y < 0) ^ px ^ py
        banks[pivot < 0].append((min(a, b), max(a, b), int(bad)))
    if list(map(len, banks)) != [15, 15]:
        raise ValueError("expected two complete fifteen-row banks")
    return tuple(tuple(sorted(bank)) for bank in banks)


def pool_stars(weighted_stars, coordinates, *, keep_bank_order=False):
    """Combine identical pairs of signed-parity banks after transporting exterior gauges."""
    signatures = Counter()
    for star, weight in weighted_stars:
        if type(weight) is not int or weight < 1:
            raise ValueError("expected a positive integer star multiplicity")
        signature = ordered_star_signature(star, coordinates)
        if not keep_bank_order:
            signature = tuple(sorted(signature))
        signatures[signature] += weight
    rows = {}
    for i, signature in enumerate(sorted(signatures), 1):
        for bank, entries in enumerate(signature):
            for a, b, bad in entries:
                rows[-i, a, b] = bank, bad, signatures[signature]
    return rows


def bank_costs(rows, exterior):
    scores = defaultdict(lambda: [0, 0])
    for (pivot, a, b), (bank, bad, weight) in rows.items():
        losses = scores[pivot]
        if exterior[a] ^ exterior[b] == bad:
            losses[bank] += weight
    return scores


def pivot_minimum(rows, exterior):
    """Minimize the sum of the two native losses with a common pivot on each signature."""
    return sum(min(costs) for costs in bank_costs(rows, exterior).values())


def pair_graph(rows):
    graph = nx.Graph()
    for (_, a, b), (_, _, weight) in rows.items():
        prior = graph.get_edge_data(a, b, default={}).get("weight", 0)
        graph.add_edge(a, b, weight=prior+weight)
    return graph


@dataclass
class ParityFit:
    word: dict
    cost: int
    forest_charge: int
    cyclic_rank: int
    tries: int


def parity_section(rows, limit):
    """Represent pair parities by 2-SAT bits, and enforce every short cyclic block exactly."""
    graph = pair_graph(rows)
    if not graph:
        return ParityFit({}, 0, 0, 0, 1)
    edges = sorted((min(a, b), max(a, b)) for a,b in graph.edges)
    pivots = sorted({s[0] for s in rows})
    pivot_var = {p: j for j, p in enumerate(pivots, 1)}
    edge_var = {e: j for j, e in enumerate(edges, 1+len(pivots))}
    n = len(pivot_var)+len(edge_var)
    all_clauses = []
    for (p,a,b), (bank,bad,_) in rows.items():
        # Forbid (z_p=bank, y_ab=bad).
        all_clauses.append(((-1 if bank else 1)*pivot_var[p], (-1 if bad else 1)*edge_var[a,b]))
    forest = nx.maximum_spanning_tree(graph, weight="weight")
    omitted = sum(graph[a][b]["weight"] for a,b in edges if not forest.has_edge(a, b))
    blocks = [sorted(block) for block in nx.biconnected_components(graph) if len(block) > 2]
    rank = sum(len(block)-1 for block in blocks)
    def realize(ones):
        exterior = {}
        for root in sorted(graph):
            if root in exterior:
                continue
            exterior[root] = 0
            pending = [root]
            while pending:
                a = pending.pop()
                for b in forest[a]:
                    if b not in exterior:
                        edge = min(a, b), max(a, b)
                        exterior[b] = exterior[a] ^ (edge_var[edge] in ones)
                        pending.append(b)
        return exterior

    model = solve_binary(n, all_clauses)
    if model is None:
        return None
    exterior = realize(model)
    cost = pivot_minimum(rows, exterior)
    if cost > omitted:
        raise ArithmeticError("pair forest undercharged a completed word")
    best = ParityFit(exterior, cost, omitted, rank, 1)
    if not cost or rank > limit:
        return best

    # Relative assignments are independent across articulation sites. Every graph cycle
    # is contained in one block, so the resulting edge parities integrate on the forest.
    tries = 1
    for bits in product((0, 1), repeat=rank):
        offset = 0
        pins = []
        for block in blocks:
            values = dict(zip(block, (0, *bits[offset:offset+len(block)-1])))
            offset += len(block)-1
            for a,b in graph.subgraph(block).edges:
                edge = min(a, b), max(a, b)
                pins.append(edge_var[edge] if values[a]^values[b] else -edge_var[edge])
        model = solve_binary(n, all_clauses, pins=pins)
        tries += 1
        if model is not None:
            word = realize(model)
            if pivot_minimum(rows, word) != 0:
                raise ArithmeticError("cycle-complete binary model failed a native row")
            return ParityFit(word, 0, omitted, rank, tries)
    best.tries = tries
    return best


def native_piece_menu(weights, limit):
    adjacent, incident = neighbors_and_rows(weights)
    total = sum(weights.values())
    degree = max(2, max(map(len, adjacent.values())))
    size, walks = 1, 1
    while size < limit and walks*degree**2 <= total:
        size += 1
        walks *= degree**2
    arity = len(next(iter(weights)))
    candidates = {frozenset(scope) for scope in weights}
    if size >= arity:
        candidates.update(s for s in connected_sets(adjacent, size) if len(s) >= arity)
    residual = dict(weights)
    balls = []
    while residual:
        part, touched = light_ball(residual, limit)
        balls.append(part)
        candidates.add(part)
        for scope in touched:
            del residual[scope]
    values = {}
    reduced = {}
    for part in candidates:
        touched = set().union(*(incident[v] for v in part))
        inside = [s for s in touched if all(v in part for v in s)]
        if inside:
            useful = frozenset(v for s in inside for v in s)
            values[useful] = sum(weights[s] for s in inside)
            reduced[part] = useful
    return values, [[reduced[s] for s in balls if s in reduced]]


def minimize_piece(rows):
    """Eliminate each private selector for given exterior bits. Return an exact local optimum."""
    if not rows:
        return {}, 0
    exterior = sorted({v for _,a,b in rows for v in (a,b)})
    best = dict.fromkeys(exterior, 0)
    value = pivot_minimum(rows, best)
    if value == 0:
        return best, value
    section = parity_section(rows, min(6, len(exterior)))
    if section is not None and section.cost < value:
        best, value = section.word, section.cost
    if value == 0:
        return best, value
    # Complementing all local exterior bits preserves every active-pair cost.
    for bits in product((0, 1), repeat=len(exterior)-1):
        word = dict(zip(exterior, (0, *bits)))
        cost = pivot_minimum(rows, word)
        if cost < value:
            best, value = word, cost
            if value == 0:
                break
    return best, value


@dataclass
class NativeFit:
    word: dict
    cost: int
    cut: int
    internal: int
    packing: object
    expected: Fraction
    arity: int
    largest_bundle: int
    before_refit: int
    rounds: int


def refit_active_pairs(rows, exterior, limit):
    """Alternate actual pivot minimization with exact affordable exterior-component fits."""
    value = pivot_minimum(rows, exterior)
    rounds = 0
    while value:
        sides = {p: int(costs[1] < costs[0]) for p, costs in bank_costs(rows, exterior).items()}
        demands = defaultdict(Counter)
        for (p,a,b), (bank,bad,weight) in rows.items():
            if sides[p] == bank:
                demands[a,b][1^bad] += weight
        graph = nx.Graph()
        graph.add_edges_from(demands)
        word = exterior.copy()
        for component in nx.connected_components(graph):
            if len(component) <= limit:
                table = {(min(a,b),max(a,b)): demands[min(a,b),max(a,b)]
                         for a,b in graph.subgraph(component).edges}
                local, _ = minimum_block(component, table)
                word.update(local)
        paid = pivot_minimum(rows, word)
        if paid >= value:
            break
        exterior, value = word, paid
        rounds += 1
    return exterior, value, rounds


def native_piece_fit(rows, site_limit, *, tolerance=Fraction(1, 8192), bundle=True):
    """Keep the physical local state space bounded even when a wrong quotient has large components."""
    if type(site_limit) is not int or site_limit < 3 or not rows:
        raise ValueError("expected a positive table with room for a ternary factor")
    graph = pair_graph(rows)
    components = tuple(nx.connected_components(graph))
    largest = max(map(len, components))
    use_bundles = bundle and largest <= isqrt(site_limit)
    layer = {v: min(part) for part in components for v in part} if use_bundles else {}
    buckets = defaultdict(list)
    for row in rows:
        p, a, b = row
        scope = (p, layer[a]) if use_bundles else row
        buckets[scope].append(row)
    arity = 2 if use_bundles else 3
    cap = max(arity, site_limit//largest) if use_bundles else site_limit
    weights = {s: sum(rows[r][2] for r in members) for s,members in buckets.items()}
    values, starts = native_piece_menu(weights, cap)
    packing = fractional_packing(weights, values, starts, tolerance=tolerance, arity=arity)
    pieces, expected = first_hit_partition(weights, packing)
    owner = {v: j for j, piece in enumerate(pieces) for v in piece}
    local = [{} for _ in pieces]
    cut = 0
    for scope, members in buckets.items():
        j = owner[scope[0]]
        if all(owner[v] == j for v in scope):
            local[j].update((r, rows[r]) for r in members)
        else:
            cut += weights[scope]
    exterior = dict.fromkeys(graph.nodes, 0)
    internal = 0
    for table in local:
        word, score = minimize_piece(table)
        exterior.update(word)
        internal += score
    paid = pivot_minimum(rows, exterior)
    if cut > expected or paid > internal + cut:
        raise ArithmeticError("rounded native factor cut undercharged the word")
    exterior, native, rounds = refit_active_pairs(rows, exterior, site_limit)
    return NativeFit(exterior, native, cut, internal, packing, expected, arity, largest, paid, rounds)


@dataclass
class NativePair:
    method: str
    block_length: int | None
    shared_cost: int | None
    costs: tuple
    words: tuple


def numbered_native_pair(printed, *, use_pair_section=True, state_power=3):
    """Select the smallest larger native loss across all candidate signed quotients."""
    if type(state_power) is not int or state_power < 1:
        raise ValueError("expected a positive enumeration exponent")
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {star.pivot: source.rows[30*j:30*(j+1)] for j, star in enumerate(source.stars)}
    exterior = {abs(v) for row in source.rows for v in row[1:]}
    physical = {abs(v): abs(v) for clause in printed for v in clause}
    limit = max(4, state_power*(len(stars).bit_length()-1))

    def complete(bits, method, length=None, price=None):
        result = [complete_literal_word(printed, source.rows, decorated, physical, stars,
                                        {v: b ^ flip for v,b in bits.items()}) for flip in (0, 1)]
        costs = tuple(cost for _,cost in result)
        if price is not None and sum(costs) > price:
            raise ArithmeticError("actual native costs exceeded the shared-pivot objective")
        return NativePair(method, length, price, costs, tuple(word for word,_ in result))

    best = complete(dict.fromkeys(exterior, 0), "constant exterior")
    if sum(best.costs) == 0:
        return best
    for length, quotient in full_block_quotients(source, block_lengths(len(stars))):
        coords = quotient.coordinates
        rows = pool_stars(((star, 1) for star in stars.values()), coords)
        def consider(word, price, method):
            bits = {v: word[coords[v][0]] ^ coords[v][1] for v in exterior}
            return complete(bits, method, length, price)
        if use_pair_section:
            section = parity_section(rows, limit)
            if section is not None:
                candidate = consider(section.word, section.cost, "pair differences")
                best = min((best, candidate), key=lambda item: (max(item.costs), sum(item.costs)))
                if sum(best.costs) == 0:
                    return best
        fit = native_piece_fit(rows, limit)
        candidate = consider(fit.word, fit.cost, "native factor packing")
        best = min((best, candidate), key=lambda item: (max(item.costs), sum(item.costs)))
        if sum(best.costs) == 0:
            return best
    return best
