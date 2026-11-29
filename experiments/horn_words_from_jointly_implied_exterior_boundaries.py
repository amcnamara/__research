"""Recover literal pivot clauses, join disjoint two-premise consequences, and fill a named word."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from joint_projection_clause_forest import horn_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def one_hole_primes(model):
    """Read the unique minimal inconsistent subset, when one exists, from deletion tests."""
    primes = {}
    for c, rows in model.by_component.items():
        if len({abs(p) for p, _, _ in rows}) != len(rows):
            raise ValueError("a pivot must meet each exterior component at most once")
        binary = [(a, b) for _, a, b in rows]
        if len(binary) == 1 or named_two_sat(model.sites[c], binary) is not None:
            continue
        necessary = [i for i in range(len(binary))
                     if named_two_sat(model.sites[c], binary[:i] + binary[i+1:]) is not None]
        if len(necessary) < len(rows) and named_two_sat(model.sites[c], [binary[i] for i in necessary]) is not None:
            return None
        primes[c] = frozenset(rows[i][0] for i in necessary)
    return primes


def consequence_triples(primes):
    """Greedily find disjoint blocks, recording both premises of every deletion."""
    by_literal = defaultdict(set)
    for c, row in primes.items():
        for v in row:
            by_literal[v].add(c)
    used = set()
    groups = []
    for x in sorted(v for v in by_literal if v > 0 and -v in by_literal):
        for left in sorted(by_literal[x]):
            for right in sorted(by_literal[-x]):
                if left in used or right in used or left == right:
                    continue
                resolvent = (primes[left] - {x}) | (primes[right] - {-x})
                if not resolvent or any(-v in resolvent for v in resolvent):
                    continue
                smallest = min(resolvent, key=lambda v: len(by_literal[v]))
                for c in sorted(by_literal[smallest] - used - {left, right}):
                    if resolvent <= primes[c]:
                        groups.append((left, right, c))
                        used.update((left, right, c))
                        break
    return tuple(groups)


def prime_orientation(names, clauses):
    pairs = {pair for row in clauses for pair in combinations(sorted(row), 2)}
    return named_two_sat(names, sorted(pairs))


@dataclass
class JointBoundaryWord:
    status: str
    primes: dict
    groups: tuple
    orientation: dict | None = None
    word: dict | None = None


def joint_boundary_word(clauses, *, half=15):
    model = ExteriorComponents(clauses, half)
    primes = one_hole_primes(model)
    if primes is None:
        return JointBoundaryWord("component has several minimal obstructions", {}, ())
    groups = consequence_triples(primes)
    omitted_consequences = {c for _, _, c in groups}
    kept = [row for c, row in primes.items() if c not in omitted_consequences]
    gauge = prime_orientation(model.pivots, kept)
    if gauge is None:
        return JointBoundaryWord("orientation conflict", primes, groups)
    names = sorted(model.pivots)
    ids = {v: i for i, v in enumerate(names, 1)}
    oriented = [tuple(ids[abs(v)] * (1 if (v > 0) ^ gauge[abs(v)] else -1) for v in row)
                for row in kept]
    least = horn_word(len(names), oriented)
    if least is None:
        return JointBoundaryWord("infeasible relations", primes, groups, gauge)
    word = {v: bit ^ gauge[v] for v, bit in zip(names, least)}
    for c, rows in model.by_component.items():
        active = [(a, b) for p, a, b in rows if word[abs(p)] == int(p < 0)]
        if len(rows) == 1:
            _, a, b = rows[0]
            word.update({abs(a): int(a > 0), abs(b): int(b > 0)})
        else:
            exterior = named_two_sat(model.sites[c], active)
            if exterior is None:
                raise ArithmeticError("a joined prime word failed an original exterior formula")
            word.update(exterior)
    if any(all(word[abs(v)] == int(v < 0) for v in row) for row in model.rows):
        raise ArithmeticError("a claimed perfect word failed a named ordinary row")
    return JointBoundaryWord("word", primes, groups, gauge, word)


def native_joint_boundary_word(printed, *, half=15):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = joint_boundary_word(rows, half=half)
    full = None if result.word is None else _physical_word(printed, rows, decorated, mapping, result.word, 0)
    return result, full


@dataclass
class CollisionProfile:
    marked: dict
    frozen_sites: dict
    bad_components: tuple
    bad_rows: int
    bad_touched_rows: int
    good_repeats: int
    all_touched_rows: int


def collision_profile(model, blocks):
    """Measure repeated pivots and failed forest conditions on the supplied retained blocks."""
    blocks = tuple(tuple(block) for block in blocks)
    included = [c for block in blocks for c in block]
    if len(set(included)) != len(included) or not set(included) <= model.sites.keys():
        raise ValueError("retained blocks must use disjoint observed component names")
    marked = {}
    frozen_sites = {}
    bad = []
    good_repeats = touched = bad_touched = 0
    for block in blocks:
        counts = Counter(abs(p) for c in block for p, _, _ in model.by_component[c])
        for c in block:
            rows = model.by_component[c]
            if len({abs(p) for p, _, _ in rows}) != len(rows):
                raise ValueError("each pivot must meet this component at most once")
            indices = tuple(i for i, (p, _, _) in enumerate(rows) if counts[abs(p)] > 1)
            marked[c] = indices
            frozen_sites[c] = set()
            if not indices:
                continue
            graph = nx.Graph((abs(a), abs(b)) for _, a, b in rows)
            if graph.number_of_edges() != len(rows):
                raise ValueError("the exterior graph must be simple")
            repeated = nx.Graph((abs(rows[i][1]), abs(rows[i][2])) for i in indices)
            touched += sum(abs(a) in repeated or abs(b) in repeated for _,a,b in rows)
            girth = nx.girth(graph)
            for nodes in nx.connected_components(repeated):
                tree = repeated.subgraph(nodes)
                if nx.is_tree(tree) and nx.diameter(tree) <= girth-3:
                    good_repeats += tree.number_of_edges()
                else:
                    frozen_sites[c].update(nodes)
            if frozen_sites[c]:
                bad.append(c)
                bad_touched += sum(abs(a) in frozen_sites[c] or abs(b) in frozen_sites[c] for _,a,b in rows)
    return CollisionProfile(marked, frozen_sites, tuple(bad), sum(len(model.by_component[c]) for c in bad),
                            bad_touched, good_repeats, touched)
