"""Encode binary clauses on an unprinted shore as proper exact-five variable rings."""

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings


def hidden_shore_records(neighbors, forbidden):
    """Each right bit is only observed as left bit plus an incident edge bit."""
    lefts = sorted({v for part in neighbors for v in part})
    left = {v: j for j, v in enumerate(lefts, 1)}
    count = len(left)
    body = []
    for r, part in enumerate(neighbors):
        if len(part) < 2 or len(set(part)) != len(part):
            raise ValueError("each hidden vertex needs at least two distinct neighbors")
        edge = list(range(count+1, count+len(part)+1))
        count += len(part)
        carries = list(range(count+1, count+len(part)))
        count += len(carries)
        for j, carry in enumerate(carries, 1):
            for scope in ((left[part[0]], left[part[j]], carry), (edge[0], edge[j], carry)):
                body.extend(literal_row(scope, h) for h in (1, 2, 4, 7))
        for j, v in enumerate(part):
            for a, b in forbidden[v, r]:
                if a not in (0, 1) or b not in (0, 1):
                    raise ValueError("a forbidden corner must specify two Boolean bits")
                hole = a | ((a ^ b) << 1)
                scope = (left[v], edge[j], carries[0])
                body.extend(literal_row(scope, hole | (padding << 2)) for padding in (0, 1))
    return count, tuple(body)


def hidden_shore_rings(neighbors, forbidden):
    count, body = hidden_shore_records(neighbors, forbidden)
    return guarded_request_rings(count, body)
