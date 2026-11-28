"""Score affine evidence on the homogeneous syndrome charts of the XOR path.

Run without arguments for the finite controls. A JSON input file takes fields k,
rows (pairs of integer masks and right sides), and charts (pairs of relative
weights and odd-syndrome probabilities). Rational numbers may be strings.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from random import Random


@dataclass(frozen=True)
class Score:
    minimum_word: int | None
    nullity: int | None
    lower: Fraction
    upper: Fraction


def positions(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def row_components(k, rows):
    """Unary rows connect to a fixed zero at site k. Return both orientations."""
    graph = [[] for _ in range(k + 1)]
    for mask, rhs in rows:
        sites = list(positions(mask))
        if not sites:
            if rhs:
                return None
            continue
        if len(sites) == 1:
            sites.append(k)
        left, right = sites
        graph[left].append((right, rhs))
        graph[right].append((left, rhs))

    labels = {}
    components = []
    for root in [k, *range(k)]:
        if root in labels:
            continue
        labels[root] = 0
        pending = [root]
        masks = [0, 0]
        while pending:
            vertex = pending.pop()
            if vertex != k:
                masks[labels[vertex]] |= 1 << vertex
            for other, rhs in graph[vertex]:
                value = labels[vertex] ^ rhs
                if other not in labels:
                    labels[other] = value
                    pending.append(other)
                elif labels[other] != value:
                    return None
        size = sum(x.bit_count() for x in masks)
        components.append((masks[1], None if root == k else masks[0], size))
    return components


def column_minimum(k, rows):
    """Solve the minimum-cardinality T-join, keeping one parallel edge per pair."""
    import networkx as nx

    columns = [[] for _ in range(k)]
    for check, (mask, _) in enumerate(rows):
        for site in positions(mask):
            columns[site].append(check)
    dummy = len(rows)
    graph = nx.Graph()
    graph.add_nodes_from(range(dummy + 1))
    for site, ends in enumerate(columns):
        if not ends:
            continue
        if len(ends) > 2:
            raise ValueError("A column has more than two incidences")
        left, right = ends if len(ends) == 2 else (ends[0], dummy)
        if not graph.has_edge(left, right):
            graph.add_edge(left, right, site=site)

    odd = {i for i, (_, rhs) in enumerate(rows) if rhs}
    if len(odd) % 2:
        odd.add(dummy)
    word = 0
    components = list(nx.connected_components(graph))
    for vertices in components:
        targets = sorted(vertices & odd)
        if len(targets) % 2:
            return None
        matching_graph = nx.Graph()
        for start in targets:
            distances = nx.single_source_shortest_path_length(graph, start)
            for end in targets:
                if start < end:
                    matching_graph.add_edge(start, end, weight=distances[end])
        for start, end in nx.min_weight_matching(matching_graph, weight="weight"):
            path = nx.shortest_path(graph, start, end)
            for first, second in zip(path, path[1:]):
                word ^= 1 << graph[first][second]["site"]
    # The incidence rank includes the dummy row, the sum of the original rows.
    return word, k - (len(graph) - len(components))


def atom(size, weight, p):
    return p**weight * (1-p)**(size-weight)


def score(k, rows, charts):
    """Return a minimum weight word and bounds on the normalized reference mass."""
    if k < 0:
        raise ValueError("k must be nonnegative")
    rows = list(rows)
    if any(mask < 0 or mask.bit_length() > k or rhs not in (0, 1) for mask, rhs in rows):
        raise ValueError("Invalid affine row")
    charts = [(Fraction(w), Fraction(p)) for w, p in charts]
    if not charts or any(w <= 0 or not 0 < p <= Fraction(1, 2) for w, p in charts):
        raise ValueError("Supply positive chart weights and odd probabilities in (0, 1/2]")
    total = sum(w for w, _ in charts)
    zero = Score(None, None, Fraction(0), Fraction(0))
    if all(mask.bit_count() <= 2 for mask, _ in rows):
        components = row_components(k, rows)
        if components is None:
            return zero
        word = 0
        for first, second, _ in components:
            word |= first if second is None or first.bit_count() <= second.bit_count() else second
        mass = Fraction(0)
        for w, p in charts:
            piece = w
            for first, second, size in components:
                value = atom(size, first.bit_count(), p)
                if second is not None:
                    value += atom(size, second.bit_count(), p)
                piece *= value
            mass += piece
        nullity = sum(second is not None for _, second, _ in components)
        return Score(word, nullity, mass / total, mass / total)

    result = column_minimum(k, rows)
    if result is None:
        return zero
    word, nullity = result
    mass = sum(w * atom(k, word.bit_count(), p) for w, p in charts) / total
    return Score(word, nullity, mass, min(Fraction(1), (1 << nullity) * mass))


def controls():
    charts = [(Fraction(5, 7), Fraction(1, 7)), (Fraction(9, 8), Fraction(2, 5))]
    cases = [(0, []), (0, [(0, 1)]), (5, [(7, 1), (7, 1)]),
             (7, [(7, 1), (7, 0), (56, 1)]), (7, [(15, 1), (56, 0), (96, 1)])]
    # Every boundary of K3,3. Its six odd vertices exercise nontrivial matching.
    cubic = [sum(1 << (3*i+j) for j in range(3)) for i in range(3)]
    cubic += [sum(1 << (3*i+j) for i in range(3)) for j in range(3)]
    for boundary in range(64):
        cases.append((9, [(mask, (boundary >> i) & 1) for i, mask in enumerate(cubic)]))
    rng = Random(841)
    for k in range(1, 9):
        for _ in range(24):
            pair_masks = [0] + [1 << i for i in range(k)]
            pair_masks += [(1 << i) | (1 << j) for i, j in combinations(range(k), 2)]
            cases.append((k, [(rng.choice(pair_masks), rng.randrange(2)) for _ in range(rng.randrange(k+4))]))
            check_count = rng.randrange(1, k+4)
            masks = [0] * check_count
            for site in range(k):
                for index in rng.sample(range(check_count), rng.randrange(min(2, check_count)+1)):
                    masks[index] |= 1 << site
            cases.append((k, [(mask, rng.randrange(2)) for mask in masks]))

    exact = joined = feasible = words = 0
    for k, rows in cases:
        result = score(k, rows, charts)
        admissible = [x for x in range(1 << k) if all((mask & x).bit_count() % 2 == rhs for mask, rhs in rows)]
        exact_case = all(mask.bit_count() <= 2 for mask, _ in rows)
        exact += exact_case
        joined += not exact_case
        words += 1 << k
        if not admissible:
            assert result == Score(None, None, 0, 0)
            continue
        feasible += 1
        assert result.minimum_word in admissible
        assert result.minimum_word.bit_count() == min(x.bit_count() for x in admissible)
        assert len(admissible) == 1 << result.nullity
        expected = sum(w * sum(atom(k, x.bit_count(), p) for x in admissible) for w, p in charts) / sum(w for w, _ in charts)
        assert result.lower <= expected <= result.upper
        if exact_case:
            assert result.lower == result.upper == expected
    print(f"{exact} signed-component scores and {joined} T-join bounds tested on {words:,} words, {feasible} feasible systems.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    args = parser.parse_args()
    if args.input is None:
        controls()
    else:
        instance = json.loads(args.input.read_text(), parse_float=Fraction)
        result = score(instance["k"], instance["rows"], instance["charts"])
        print(json.dumps({"minimum_word": result.minimum_word, "nullity": result.nullity,
                          "lower": str(result.lower), "upper": str(result.upper)}))
