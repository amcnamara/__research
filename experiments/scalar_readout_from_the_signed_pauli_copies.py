"""Recover a Boolean readout on the old folded questions from the even parts of Pauli copies."""

from collections import defaultdict
from fractions import Fraction

from rounding_named_pauli_clause_measurements import symplectic


def signed_bilinear(banks, first, second):
    """Each bank gives proper ordered pairs with signed joint mass, including its bank weight."""
    return [
        sum((mass * (first[x]*second[y] + first[y]*second[x]) for x,y,mass in bank), Fraction()) / 2
        for bank in banks
    ]


def absolute_score(banks, table):
    return sum(abs(value) for value in signed_bilinear(banks, table, table))


def round_old_names(banks, table):
    """Maximize the oriented sum by conditional expectation, using distinct names in each edge."""
    oriented = [1 if value >= 0 else -1 for value in signed_bilinear(banks, table, table)]
    neighbors = {site: defaultdict(Fraction) for site in table}
    for sign,bank in zip(oriented,banks):
        for x,y,mass in bank:
            if x == y:
                raise ValueError("folded pair endpoints must have different names")
            neighbors[x][y] += sign * mass
            neighbors[y][x] += sign * mass
    result = dict(table)
    for site,edges in neighbors.items():
        coefficient = sum(weight*result[other] for other,weight in edges.items())
        result[site] = 1 if coefficient >= 0 else -1
    return result


def decode_folded_readout(banks, even_parts, width):
    """Compute the mean ordinary correlation and a single old sign table reaching half of it.

    The exterior sign averages are supplied in their original name coordinates. At fixed width
    this scans a constant number of axis pairs and a polynomial number of actual folded rows.
    Masses in banks and mean bits in even_parts use exact rationals.
    """
    axes = range(4**width)
    if set(even_parts) != set(axes):
        raise ValueError("a complete table of even parts is required")
    names = set(even_parts[0])
    if any(set(row) != names or any(abs(v) > 1 for v in row.values()) for row in even_parts.values()):
        raise ValueError("each axis must supply bounded means on the same old names")
    if any(x == y for bank in banks for x,y,_ in bank):
        raise ValueError("a diagonal edge cannot be independently rounded")

    magnitude = Fraction()
    best_score = -1
    selected = None
    for pivot in axes:
        totals = [Fraction() for _ in banks]
        active = 0
        for first in axes:
            if symplectic(first,pivot,width):
                continue
            second = first ^ pivot
            values = signed_bilinear(banks,even_parts[first],even_parts[second])
            totals = [a+b for a,b in zip(totals,values)]
            active += 1
            score = sum(abs(v) for v in values)
            if score > best_score:
                best_score,selected = score,(first,second)
        magnitude += sum(abs(v) for v in totals) / (len(axes)*active)

    first,second = (even_parts[a] for a in selected)
    probes = [{x: Fraction(first[x] + sign*second[x], 2) for x in first} for sign in (1,-1)]
    probe = max(probes,key=lambda f:absolute_score(banks,f))
    scalar = round_old_names(banks,probe)
    return magnitude,scalar
