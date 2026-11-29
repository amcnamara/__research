"""Find complete four-row charts on connected linear lifts from anonymous clauses."""

from collections import deque

from free_fiber_components_on_four_lifts import passing_word_by_components
from matching_errors_in_four_lift_quartets import ReceivedFourLift


def _links(rows):
    links = {}
    for row in rows:
        if len(row) != 3 or any(type(lit) is not int or not lit for lit in row):
            raise ValueError("expected proper signed ternary clauses")
        names = tuple(map(abs, row))
        if len(set(names)) != 3:
            raise ValueError("a clause repeats a site")
        for i, name in enumerate(names):
            a, b = names[i-1], names[i-2]
            link = links.setdefault(name, {})
            if a in link or b in link:
                raise ValueError("two rows contain the same pair of physical sites")
            link[a], link[b] = b, a
    if not links:
        raise ValueError("the source is empty")
    return links


def _propagate(links, first, second):
    partner = {first: second, second: first}
    pending = deque([(first, second)])
    while pending:
        a, b = pending.popleft()
        left, right = links[a], links[b]
        if left.keys() != right.keys():
            return None
        for v in left:
            # The two matchings must alternate around four distinct vertices.
            w = left[right[v]]
            if w == v or right[left[v]] != w:
                return None
            if v in partner:
                if partner[v] != w:
                    return None
            elif w in partner:
                return None
            else:
                partner[v], partner[w] = w, v
                pending.append((v, w))
    if len(partner) != len(links):
        return None
    return sorted((u, v) for u, v in partner.items() if u < v)


def fiber_charts(rows):
    """Yield every candidate fiber pairing on a connected simple linear base."""
    links = _links(rows)
    root = min(links)
    for other in sorted(links):
        if other != root and links[other].keys() == links[root].keys():
            pairs = _propagate(links, root, other)
            if pairs is not None:
                yield pairs


def passing_from_rows(rows):
    """Return a checked ordinary word using only literal clauses, on a connected lift."""
    rows = tuple(rows)
    for pairs in fiber_charts(rows):
        try:
            received = ReceivedFourLift(rows, pairs)
            word, stats = passing_word_by_components(received)
        except ValueError:
            # An unsigned pairing may fail the signed promise.
            continue
        if 12 * stats["loss"] <= len(rows):
            return word, stats
    raise ValueError("no connected four-row chart produced a certified word")
