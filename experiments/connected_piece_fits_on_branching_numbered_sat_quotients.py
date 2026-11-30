"""Find low-charge connected pieces directly in a received signed quartet table."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import chain, combinations

from css_regular_recognition import linear_solve
from measured_cuts_on_the_numbered_folded_sat_quotient import light_ball
from numbering_and_sibling_pairs_on_both_native_sat_printers import (
    full_block_quotients, record_from_native,
)
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    bank_counts, complete_literal_word, first_occurrence_frame, price_orientations,
)
from weak_starts_from_the_signed_pivot_pair_quotient import minimum_block


def neighbors_and_rows(table):
    incident = defaultdict(set)
    adjacent = defaultdict(set)
    for scope in table:
        for v in scope:
            incident[v].add(scope)
        for v, w in combinations(scope, 2):
            adjacent[v].add(w)
            adjacent[w].add(v)
    return adjacent, incident


def connected_sets(adjacent, limit):
    """Enumerate every nonempty connected vertex set up to the given size."""
    level = {frozenset((v,)) for v in adjacent}
    for size in range(1, limit+1):
        if not level:
            break
        yield from level
        if size < limit:
            following = set()
            for part in level:
                for v in set().union(*(adjacent[u] for u in part)) - part:
                    following.add(part | {v})
            level = following


def largest_weight_components(scopes):
    top = max(scopes.values())
    graph, _ = neighbors_and_rows({s: w for s, w in scopes.items() if w == top})
    remaining = set(graph)
    while remaining:
        root = remaining.pop()
        part, stack = {root}, [root]
        while stack:
            neighbors = graph[stack.pop()] & remaining
            remaining.difference_update(neighbors)
            part.update(neighbors)
            stack.extend(neighbors)
        yield frozenset(part)


@dataclass
class PieceFit:
    pieces: tuple
    cut_weight: int
    internal_loss: int
    touched_weight: int
    orientation: object


def connected_fit(counts, pivots):
    """Use a polynomial search palette and bounded exact fits on all supplied inputs."""
    if type(pivots) is not int or pivots < 1:
        raise ValueError("expected the number of explicitly represented pivots")
    for scope, values in counts.items():
        if (len(scope) != 4 or len(set(scope)) != 4 or not sum(values.values())
                or any(t not in (0, 1) or type(w) is not int or w < 0 for t, w in values.items())):
            raise ValueError("expected four distinct types and nonnegative signed counts")
    remaining = {s: sum(w.values()) for s, w in counts.items()}
    whole = sum(remaining.values())
    if whole not in (pivots, 225*pivots):
        raise ValueError("expected the complete cyclic or full-bank evidence")
    table_limit = max(1, 3*(pivots.bit_length()-1))
    word = {v: 0 for s in counts for v in s}
    pieces = []
    cut = internal = touched_weight = 0
    while remaining:
        adjacent, incident = neighbors_and_rows(remaining)
        degree = max(2, max(map(len, adjacent.values())))
        limit, walks = 1, 1
        while walks*degree**2 <= pivots:
            limit += 1
            walks *= degree**2

        # Extra affordable pieces improve small inputs. Every exhaustive candidate is priced.
        ball, _ = light_ball(remaining, table_limit)
        candidates = [ball]
        candidates.extend(s for s in largest_weight_components(remaining) if len(s) <= table_limit)
        def charge(part):
            touched = set().union(*(incident[v] for v in part))
            weight = sum(remaining[s] for s in touched)
            cross = sum(remaining[s] for s in touched if not part.issuperset(s))
            key = Fraction(cross, weight), -weight, len(part), tuple(sorted(part))
            return key, touched, cross, weight

        best = None
        for part in chain(candidates, connected_sets(adjacent, min(limit, table_limit))):
            key, touched, cross, weight = charge(part)
            if best is None or key < best[0]:
                best = key, part, touched, cross, weight
        _, part, touched, cross, weight = best
        inside = {s: counts[s] for s in sorted(touched) if part.issuperset(s)}
        local, paid = minimum_block(part, inside)
        pieces.append(part)
        word.update(local)
        cut += cross
        internal += paid
        touched_weight += weight
        for s in touched:
            del remaining[s]
    assigned = {v for part in pieces for v in part}
    pieces.extend(frozenset((v,)) for v in sorted(set(word) - assigned))
    oriented = price_orientations(counts, pieces, word)
    if touched_weight != whole or oriented.loss > internal + cut:
        raise ArithmeticError("double counting or an undercharged signed cut")
    return PieceFit(tuple(pieces), cut, internal, touched_weight, oriented)


def numbered_tree_words(printed):
    """Use numbered clauses only. Try the paired quotient, then all registered block sizes."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    rows = source.rows
    groups = {record.pivot: list(rows[30*i:30*i+30]) for i, record in enumerate(source.stars)}
    exterior_names = {abs(lit) for group in groups.values() for row in group for lit in row[1:]}
    pivots = len(groups)
    mapping = {v: v for clause in printed for v in map(abs, clause)}

    def both(exterior):
        return tuple(complete_literal_word(printed, rows, decorated, mapping, groups,
                                           {v: b ^ flip for v, b in exterior.items()})
                     for flip in (0, 1))

    # The all-odd fallback is directly recognized, including on an unknown branch.
    positions = {v: i for i, v in enumerate(sorted(exterior_names | set(groups)))}
    equations = [(sum(1 << positions[abs(v)] for v in row), 1 ^ (sum(v < 0 for v in row) % 2))
                 for row in rows]
    all_odd = linear_solve(equations)
    if all_odd is not None:
        out = both({v: (all_odd >> positions[v]) & 1 for v in exterior_names})
        return "all odd", None, out

    def candidates():
        yield from full_block_quotients(source, [2])
        # Trying every divisor also covers explicit nonregistered replication controls.
        lengths = [i for i in range(1, pivots+1) if i != 2 and pivots % i == 0]
        yield from full_block_quotients(source, lengths)

    best = None
    for length, quotient in candidates():
        coordinates = quotient.coordinates
        counts = bank_counts(groups, coordinates, True)
        frame = first_occurrence_frame(groups, coordinates)
        canonical = {}
        for scope, weights in sorted(counts.items()):
            change = sum(frame[v] for v in scope) % 2
            canonical[scope] = {t ^ change: n for t, n in weights.items()}
        fit = connected_fit(canonical, pivots)
        raw = {}
        for v in exterior_names:
            t, phase = coordinates[v]
            raw[v] = fit.orientation.word[t] ^ frame[t] ^ phase
        out = both(raw)
        score = max(paid for _, paid in out)
        if best is None or score < best[0]:
            best = score, length, fit, out
        if 1000*score < 19*pivots:
            break
    return (None, None, ()) if best is None else best[1:]
