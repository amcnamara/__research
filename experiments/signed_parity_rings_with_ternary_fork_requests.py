"""Build connected exact-five inputs on which the affine fork quotient and earlier frames differ."""

from collections import Counter, defaultdict

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from independent_separating_parities_for_two_scope_sat import two_scope_word
from reframing_safe_matching_on_two_signed_sat_regions import signed_rows
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


def guarded_parity_rings(n, scopes, charges):
    """Give each mixed variable its own opposite-occurrence clause and connect the positive rings."""
    if n < 3 or len(scopes) != len(charges) or set().union(*map(set, scopes)) != set(range(n)):
        raise ValueError("expected parity scopes covering all named backbone sites")
    if any(len(t) != 3 or len(set(t)) != 3 for t in scopes) or any(b not in (0, 1) for b in charges):
        raise ValueError("expected proper ternary parities with Boolean right-hand sides")
    body = []
    for scope, rhs in zip(scopes, charges, strict=True):
        sites = tuple(j+1 for j in scope)
        body.extend(literal_row(sites, hole) for hole in range(8) if hole.bit_count()%2 != rhs)
    return guarded_request_rings(n, body)


def guarded_request_rings(n, body):
    """Connect signed ternaries on 1..n with private opposite-occurrence guards."""
    if n < 3 or any(len(row) != 3 or not all(1 <= abs(v) <= n for v in row) for row in body):
        raise ValueError("expected signed ternary records on the designated sites")
    pure = tuple(range(1, n+1))
    mixed = tuple(range(n+1, 2*n+1))
    rows = [(p, -z, z) for p, z in zip(pure, mixed, strict=True)]
    rows.extend(tuple(pure[(i+j) % n] for j in range(3)) for i in range(n))
    rows.extend(tuple(v+n if v > 0 else v-n for v in row) for row in body)

    positive, negative = defaultdict(list), defaultdict(list)
    for c in range(2*n, len(rows)):
        for j, lit in enumerate(rows[c]):
            (positive if lit > 0 else negative)[abs(lit)].append(3*c+j)
    orders = {v: [3*i+2] + positive[v] + negative[v] + [3*i+1] for i, v in enumerate(mixed)}
    return binary_ring_reprint(rows, allow_repeated_sites=True, ring_orders=orders)


def ordered_ring_ports(encoding):
    """Give the central spares last place and each singleton the first port of its fork."""
    occurrences = [v for clause in encoding.original for v in clause]
    links = [encoding.links(i) for i in range(len(occurrences))]
    transitions = [(a, b) for ring in encoding.rings.values() for a, b in zip(ring, ring[1:]+ring[:1])]
    dead = {links[a][4] for a, b in transitions if occurrences[a] > 0 > occurrences[b]}
    # Each low has its own spare. This order also puts a fork's singleton first at that high.
    spares = [v for _, _, _, _, rd, cd in links for v in (rd, cd)]
    order = sorted(spares, key=lambda v: (v in dead, v))
    for lit, (incoming, outgoing, signal, _, _, _) in zip(occurrences, links, strict=True):
        first, second = (outgoing, incoming) if lit > 0 else (incoming, outgoing)
        order.extend((first, second, signal))
    order.extend(t[3] for t in links)
    names = {v: i for i, v in enumerate(order, 1)}
    counts = signed_rows(Counter(encoding.rows), names)
    ports = [tuple(names[v] for v in row) for row in links]
    return counts, ports, transitions, len(dead)


def attaining_ring_counts(encoding):
    """Choose one signed old presentation for the request matcher and both frame conversions."""
    counts, ports, transitions, dead_count = ordered_ring_ports(encoding)
    occurrences = [v for clause in encoding.original for v in clause]
    parity = two_scope_word(counts)
    if len(parity.omitted) != dead_count:
        raise ArithmeticError("the signed ring rank differs from the central-low count")
    word = dict(parity.word)
    owners = set()
    for c in range(len(encoding.original)):
        parts = []
        for j in range(3):
            _, _, f, t, _, spare = ports[3*c+j]
            support, rhs = parity.equations[tuple(sorted((f, t, spare)))]
            if rhs != 1:
                raise ArithmeticError("the unsigned nomination should demand one")
            parts.append((f, t, support))
        owner = next(j for j in (1, 2) if parts[j][2] != (parts[j][1],))
        owners.add(3*c+owner)
        for j, (f, t, support) in enumerate(parts):
            word[t] = int(j != owner)
            word[f] = 1-word[t] if len(support) == 2 else 1
    for a, b in transitions:
        left, right = ports[a][1], ports[b][0]
        if occurrences[a] > 0 > occurrences[b]:
            continue
        if occurrences[a] < 0 < occurrences[b]:
            if a//3 != b//3 or int(a in owners) + int(b in owners) != 1:
                raise ValueError("the shared ring edge must have one nomination owner at its clause")
            support, _ = parity.equations[tuple(sorted((left, right, ports[a][4])))]
            word[left] = int(len(support) == 1 or a not in owners)
            word[right] = int(len(support) == 1 or b not in owners)
        else:
            word[left] = int(occurrences[a] < 0)
            word[right] = int(occurrences[b] > 0)
    if any(sum(word[v] for v in support)%2 != rhs for support, rhs in parity.equations.values()):
        raise ArithmeticError("the signed frame missed one of the receiver's chosen affine equations")
    return signed_rows(counts, {v: -v if bit else v for v, bit in word.items()})
