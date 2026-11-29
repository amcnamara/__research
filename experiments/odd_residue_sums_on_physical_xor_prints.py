"""Odd-modulus literal sums on the public, compact four-corner physical prints."""

from collections import defaultdict
from fractions import Fraction


def field_bit(value, index):
    """Index -1 is the sign, other indices address the magnitude from bit zero."""
    if index == -1:
        return int(value < 0)
    if index < -1:
        raise ValueError("invalid sign-and-magnitude bit")
    return (abs(value) >> index) & 1


def charge_sum(projection, terms, modulus):
    """Pull a whole-print sum of (row, literal, field bit, weight) back to charges."""
    if modulus < 2:
        raise ValueError("a residue modulus must be at least two")
    offset = 0
    coeff = [0] * len(projection.body)
    for j, literal, index, weight in terms:
        if not 0 <= literal < 3:
            raise IndexError("a microscopic clause has three literals")
        e = projection.owner(j)
        lo = field_bit(projection.zeros.row(j)[literal], index)
        offset += weight * lo
        if e is not None:
            hi = field_bit(projection.ones.row(j)[literal], index)
            coeff[e] += weight * (hi - lo)
    return offset % modulus, tuple(a % modulus for a in coeff)


def separated_blocks(forms, coefficients, modulus):
    """Pack maximal nonzero supports at distance at least three in the overlap graph."""
    if len(forms) != len(coefficients):
        raise ValueError("one coefficient is required per charge")
    active = [i for i, a in enumerate(coefficients) if a % modulus]
    if any(not forms[i] for i in active) or len({forms[i] for i in active}) != len(active):
        raise ValueError("this packing certificate requires distinct, nonempty active supports")
    incident = defaultdict(set)
    for i in active:
        bits = forms[i]
        while bits:
            bit = bits & -bits
            incident[bit].add(i)
            bits ^= bit
    neighbors = {i: set() for i in active}
    for edges in incident.values():
        for i in edges:
            neighbors[i].update(edges - {i})
    maximal = [i for i in active if not any(forms[i] & ~forms[j] == 0 for j in neighbors[i])]
    selected, blocked = [], set()
    for i in maximal:
        if i not in blocked:
            selected.append(i)
            blocked.add(i)
            blocked.update(neighbors[i])
            for j in neighbors[i]:
                blocked.update(neighbors[j])
    return tuple(selected)


def even_residues(length, modulus):
    """Exact counts of residues of a binomial weight, under fair and even inputs."""
    if length < 1 or modulus < 2:
        raise ValueError("expected positive length and a nontrivial modulus")
    state = [[0]*modulus for _ in range(2)]
    state[0][0] = 1
    for _ in range(length):
        state = [[state[p][j] + state[1-p][(j-1) % modulus] for j in range(modulus)]
                 for p in range(2)]
    return state[0], [ev+odd for ev, odd in zip(*state, strict=True)]


def even_residue_tv(length, modulus):
    even, fair = even_residues(length, modulus)
    return Fraction(sum(abs(2*x-y) for x, y in zip(even, fair, strict=True)), 2 << length)


def physical_mask_terms(projection, support, mask):
    """Offset and signed-address-bit terms for the masked weight of selected charges."""
    if support < 0 or support.bit_length() > len(projection.body):
        raise ValueError("support outside the body")
    terms = []
    offset = 0
    for e in range(support.bit_length()):
        if support >> e & 1:
            complement = (mask >> e) & 1
            offset += 1 - complement
            terms.append((projection.charge_row(e), 2, -1, 1 if complement else -1))
    return offset, terms


def masked_parity_read(word, support, mask, modulus):
    """One weighted residue, with its known offset, then nearest-mean unwrapping."""
    size = support.bit_count()
    residue = ((word ^ mask) & support).bit_count() % modulus
    # Pick the representative nearest size/2, with a fixed tie convention.
    rep = residue + modulus * ((size - 2*residue + modulus) // (2*modulus))
    return (rep + (mask & support).bit_count()) % 2
