"""Price the two actual choices at every articulation and recover a least-cost odd word."""

from collections import defaultdict
from itertools import combinations

import networkx as nx

from a_received_common_orientation_for_signed_nomination_costs import affine_minimum
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges, indices, minimum_join
from marked_cographic_syndromes_on_antipodal_horn_regions import minimum_paid_changes, priced_nomination_word
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns


class UnsupportedBlock(ValueError):
    """A feasible conditional has neither an affordable linear interface nor a graphic matrix."""


def local_support(columns, weights, width, record):
    full, _ = standard_columns(columns)
    standard = full[:-1]
    rank = max(standard, default=0).bit_length()
    target = full[-1]
    if target.bit_length() > rank:
        return None
    graph = graphic_edges(standard, rank)
    if graph is None:
        if min(rank, len(weights)-rank) > width:
            raise UnsupportedBlock()
        record("affine", len(weights), rank)
        return affine_minimum(columns[:-1], columns[-1], weights, width)[1]
    record("join", len(weights), rank)
    basis = {col:i for i,col in enumerate(standard) if col.bit_count() == 1}
    particular = {basis[1 << j] for j in indices(target)}
    return minimum_join(graph, [j in particular for j in range(len(graph))], weights)


def cut_blocks(price):
    rows = defaultdict(list)
    primal = nx.Graph()
    primal.add_nodes_from(price.columns)
    for v, col in price.columns.items():
        for j in indices(col):
            rows[j].append(v)
    for scope in rows.values():
        primal.add_edges_from(combinations(scope, 2))
    blocks = [tuple(sorted(b)) for b in nx.biconnected_components(primal)]
    blocks.extend((v,) for v in nx.isolates(primal))
    blocks.sort()
    masks = [0]*len(blocks)
    first, edges = {}, {}
    for i, sites in enumerate(blocks):
        for v in sites:
            first.setdefault(v, i)
        for a,b in primal.subgraph(sites).edges:
            edges[tuple(sorted((a,b)))] = i
    for j, scope in rows.items():
        owner = first[scope[0]] if len(scope) == 1 else edges[tuple(sorted(scope[:2]))]
        masks[owner] |= 1 << j
    return blocks, masks


def conditional_block(price, sites, mask, boundary, required, messages, solve):
    floor = 0
    target = price.syndrome & mask
    base = {}
    local_cols, weights = {}, {}
    for v in sites:
        col = price.columns[v] & mask
        if v == boundary:
            base[v] = required
        else:
            zero, one = messages[v]
            if zero is None and one is None:
                return None
            bit = int(zero is None or one is not None and one < zero)
            base[v] = bit
            floor += one if bit else zero
            if zero is not None and one is not None:
                local_cols[v] = col
                weights[v] = abs(one-zero)
        if base[v]:
            target ^= col
    changes = minimum_paid_changes(local_cols, weights, target, solve)
    if changes is None:
        return None
    flipped, extra = changes
    return floor+extra, {v: b ^ (v in flipped) for v,b in base.items()}


def block_price_word(price, width=None, record=lambda *args: None):
    if width is None:
        width = max(1, len(price.columns).bit_length())
    blocks, masks = cut_blocks(price)
    if price.syndrome & ~sum(masks):
        return None
    tree = nx.Graph()
    for i, sites in enumerate(blocks):
        tree.add_edges_from((("b",i), ("v",v)) for v in sites)
    solve = lambda cols, weights: local_support(cols, weights, width, record)
    chosen = {}
    total = 0
    for component in nx.connected_components(tree):
        def root_key(block):
            shared = sum(tree.degree[variable] > 1 for variable in tree[block])
            return shared, len(blocks[block[1]]), -block[1]
        root = max((x for x in component if x[0] == "b"), key=root_key)
        traversal = nx.bfs_tree(tree, root)
        messages, traces = {}, {}
        try:
            for kind,i in reversed(list(traversal)):
                children = list(traversal.successors((kind,i)))
                if kind == "v":
                    scores = []
                    for bit in (0,1):
                        subtree = [traces[b][bit] for _,b in children]
                        scores.append(None if any(s is None for s in subtree) else
                                      bit*price.weights[i]+sum(s[0] for s in subtree))
                    messages[i] = scores
                else:
                    parent = next(iter(traversal.predecessors((kind,i))), None)
                    boundary = None if parent is None else parent[1]
                    options = (None,) if boundary is None else (0,1)
                    traces[i] = {b: conditional_block(price, blocks[i], masks[i], boundary, b, messages, solve)
                                 for b in options}
        except UnsupportedBlock:
            return None
        optimum = traces[root[1]][None]
        if optimum is None:
            return None
        total += optimum[0]
        for kind,i in traversal:
            if kind == "b":
                parent = next(iter(traversal.predecessors((kind,i))), None)
                bit = None if parent is None else chosen[parent[1]]
                chosen.update(traces[i][bit][1])
    syndrome = 0
    for v, bit in chosen.items():
        if bit:
            syndrome ^= price.columns[v]
    if syndrome != price.syndrome or total != sum(price.weights[v] for v,b in chosen.items() if b):
        raise ArithmeticError("the block witnesses failed their common signed target or price")
    word = {v: price.baseline[v] ^ bit for v,bit in chosen.items()}
    numerator = price.baseline_total+total-price.request_total
    if numerator < 0 or numerator % 2:
        raise ArithmeticError("the original odd word has an invalid true count")
    return word, numerator//2, total


def block_nomination_word(tables, *, rows=None, width=None, record=lambda *args: None):
    return priced_nomination_word(tables, rows, lambda p: block_price_word(p, width, record))
