"""Exact support of the projectively weighted model count on an incidence forest."""

from fractions import Fraction


def _site_message(children):
    """Count activities below the site, before including its own activity."""
    zero = one = both = 1
    for zero_only, one_only, shared in children:
        zero *= zero_only + shared
        one *= one_only + shared
        both *= shared
    return zero - both, one - both, both


def _clause_message(children, q):
    """Return false-only, true-only and both counts for the parent literal."""
    unrestricted = false = joint = point_mass = 1
    for false_only, true_only, shared in children:
        # Charge the child's activity. U is its unrestricted score, F its
        # false entry. On U,F != 0 the ratio F/U is uniform plus a mass at 1.
        unrestricted *= q * (false_only + true_only + shared)
        false *= q * (false_only + shared)
        joint *= q * false_only + (q - 1) * shared
        point_mass *= q * false_only
    # Products of the ratios are again uniform plus a mass at 1.
    equal = (joint + (q - 2) * point_mass) // (q - 1)
    return false - joint, equal, unrestricted - equal


def forest_support(nvars, clauses, q) -> Fraction:
    """Probability that the signed CNF's score over GF(q) is nonzero.

    Each of the nvars named sites independently receives a uniform point of
    the projective line over GF(q). The caller supplies a prime power q.
    Site names are integers 1 through nvars. Within a clause repeated
    literals collapse, and tautological clauses drop out. Clause occurrences
    otherwise stay distinct. A cycle in the normalized incidence graph
    raises ValueError. Traversal and integer operation counts are linear in
    the number of sites, clauses and literal occurrences.
    """
    if type(nvars) is not int or nvars < 0:
        raise ValueError("nvars must be a nonnegative integer")
    if type(q) is not int or q < 2:
        raise ValueError("q must be a prime power of size at least two")

    graph = [[] for _ in range(nvars)]
    has_empty = False
    for clause in clauses:
        literals = set()
        for literal in clause:
            if type(literal) is not int or not 1 <= abs(literal) <= nvars:
                raise ValueError("invalid literal")
            literals.add(literal)
        if any(-literal in literals for literal in literals):
            continue
        if not literals:
            has_empty = True
            continue
        clause_id = len(graph)
        graph.append([])
        for literal in literals:
            site = abs(literal) - 1
            positive = literal > 0
            graph[site].append((clause_id, positive))
            graph[clause_id].append((site, positive))

    parents = [-1] * len(graph)
    messages = {}

    def children(node):
        for neighbor, positive in graph[node]:
            if neighbor != parents[node]:
                left, right, both = messages.pop(neighbor)
                # Swap between site values 0/1 and literal values false/true.
                yield (left, right, both) if positive else (right, left, both)

    count = 1
    for root in range(nvars):
        if parents[root] != -1:
            continue
        parents[root] = root
        order = [root]
        for node in order:
            for neighbor, _ in graph[node]:
                if neighbor == parents[node]:
                    continue
                if parents[neighbor] != -1:
                    raise ValueError("cycle in normalized clause incidence graph")
                parents[neighbor] = node
                order.append(neighbor)

        for node in reversed(order):
            if node < nvars:
                messages[node] = _site_message(children(node))
            else:
                messages[node] = _clause_message(children(node), q)
        count *= q * sum(messages.pop(root))

    return Fraction(0) if has_empty else Fraction(count, (q + 1) ** nvars)
