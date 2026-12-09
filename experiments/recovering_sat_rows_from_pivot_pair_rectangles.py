"""Repair near-odd signed SAT rows using rectangles in the received pivot/pair incidence graph."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from css_regular_recognition import linear_solve
from packed_numbered_words_on_physical_sat_conflicts import PackedNative


def observations(rows):
    """Each edge of this graph is one observed signed ternary equation."""
    by_pivot = defaultdict(set)
    by_pair = defaultdict(set)
    labels = {}
    for pivot, a, b in rows:
        p = abs(pivot)
        edge = tuple(sorted((abs(a), abs(b))))
        if edge[0] == edge[1] or edge in by_pivot[p]:
            raise ValueError("expected a single proper row at each pivot and pair")
        by_pivot[p].add(edge)
        by_pair[edge].add(p)
        labels[p, edge] = 1 ^ ((int(pivot < 0) + int(a < 0) + int(b < 0)) % 2)
    return by_pivot, by_pair, labels


def containing_rectangle(p, edge, by_pivot, by_pair, side):
    """Find one balanced biclique through this incidence; pair labels are physical site pairs."""
    hosts = by_pair[edge]
    if len(hosts) < side or len(by_pivot[p]) < side:
        return None
    candidates = sorted(f for f in by_pivot[p] - {edge} if len(hosts & by_pair[f]) >= side)
    if len(candidates) < side-1:
        return None

    def select(edges):
        common = hosts.intersection(*(by_pair[f] for f in edges))
        if len(common) >= side:
            pivots = (p, *sorted(common-{p})[:side-1])
            return pivots, (edge, *edges)
        return None

    # Overlapping whole neighborhoods give economical certificates before the exhaustive test.
    for q in sorted(hosts - {p}):
        shared = [f for f in candidates if f in by_pivot[q]]
        if len(shared) >= side-1:
            answer = select(shared[:side-1])
            if answer:
                return answer
    for edges in combinations(candidates, side-1):
        answer = select(edges)
        if answer:
            return answer
    return None


def rectangle_predictions(by_pivot, by_pair, labels, side):
    if not 2 <= side <= 30:
        raise ValueError("a rectangle side must be between two and thirty")
    repaired = {}
    rectangles = 0
    least_margin = (side-1)**2
    for (p,e) in sorted(labels):
        if (p,e) in repaired:
            continue
        rectangle = containing_rectangle(p,e,by_pivot,by_pair,side)
        if rectangle is None:
            raise ValueError("an observed row lacks a covering rectangle")
        pivots, pairs = rectangle
        rectangles += 1
        for u in pivots:
            for f in pairs:
                if (u,f) in repaired:
                    continue
                votes = sum(labels[u,g] ^ labels[v,g] ^ labels[v,f]
                            for v in pivots if v != u for g in pairs if g != f)
                margin = 2*votes - (side-1)**2
                if margin == 0:
                    raise ValueError("a rectangle tied on its observed row")
                repaired[u,f] = int(margin > 0)
                least_margin = min(least_margin, abs(margin))
    return repaired, rectangles, least_margin


def integrate(labels):
    """Impose all inferred pair differences on the original named sites and pivots at once."""
    names = sorted({x for p,(a,b) in labels for x in (p,a,b)})
    slot = {v:1 << i for i,v in enumerate(names)}
    word = linear_solve((slot[p] ^ slot[a] ^ slot[b], value)
                        for (p,(a,b)),value in labels.items())
    if word is None:
        raise ValueError("corrected equations do not integrate on the received sites")
    return {v:int(bool(word & slot[v])) for p,pair in labels for v in pair}


@dataclass
class RectangleSolution:
    exterior: dict
    changed_rows: int
    rectangles: int
    least_vote_margin: int


def rectangle_exterior(rows, side=6):
    by_pivot, by_pair, labels = observations(rows)
    corrected, rectangles, margin = rectangle_predictions(by_pivot, by_pair, labels, side)
    return RectangleSolution(integrate(corrected), sum(labels[k] != v for k,v in corrected.items()),
                             rectangles, margin)


def rectangle_numbered_file(filename, side=6):
    """Read one signed numbered native file. Return both complete measured words and their costs."""
    wire = PackedNative(filename)
    solution = rectangle_exterior(wire.raw.rows, side)
    results = tuple(wire.word(solution.exterior, flip) for flip in (0,1))
    if any(word.score(wire.rows) != value for word,value in results):
        raise ArithmeticError("a predicted physical loss differs from its literal score")
    return solution, results
