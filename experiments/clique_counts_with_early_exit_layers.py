"""Recover multicolored clique counts from exact diagonal two-state readouts."""

from fractions import Fraction
from math import comb, prod


def _instance(parts, edges):
    parts = tuple(parts)
    if len(parts) < 2 or any(type(size) is not int or size < 1 for size in parts):
        raise ValueError("expected at least two nonempty parts")
    edges = frozenset(edges)
    for i, v, j, w in edges:
        if not (0 <= i < j < len(parts) and 0 <= v < parts[i] and 0 <= w < parts[j]):
            raise ValueError("edge outside the ordered parts")
    return parts, edges


def _flip(site):
    return ((site, 0, 1), (site, 1, 0))


def _constant_flip():
    return ((0, 1, 1), (0, 0, 0))


def _address_block(rows):
    """Return the first selected address's affine bit, defaulting to zero."""
    layers = [((0, 0, 0), (0, 0, 0))]
    for site, constant, toggles in reversed(rows):
        translate = [_flip(j) for j in toggles]
        if constant:
            translate.append(_constant_flip())
        layers.extend(translate)
        # If selected, reset to zero between two copies of the same translation.
        layers.append(((site, 0, 0), (site, 1, 0)))
        layers.extend(translate)
    return layers


def _test_or_reject(layers):
    # State zero rejects and state one continues at zero.
    layers.append(((0, 2, 2), (0, 0, 0)))


def _require_one(sites):
    return [((j, 0, 1), (j, 1, 1)) for j in sites]


def direct_pairs_program(parts, edges):
    """At minimum accepted weight k, every clique has exactly one word."""
    parts, edges = _instance(parts, edges)
    offsets = [sum(parts[:i]) for i in range(len(parts))]
    layers = []
    for size, off in zip(parts, offsets):
        layers.extend(_require_one(range(off, off + size)))
        _test_or_reject(layers)
    last_pair = (len(parts)-2, len(parts)-1)
    for i in range(len(parts)):
        for j in range(i+1, len(parts)):
            rows = [(offsets[i]+v, 0, [offsets[j]+w for w in range(parts[j])
                                       if (i, v, j, w) in edges]) for v in range(parts[i])]
            layers.extend(_address_block(rows))
            if (i, j) != last_pair:
                _test_or_reject(layers)
    return sum(parts), tuple(layers), 0


def _tagged_labels(parts, include_signs=True):
    last = len(parts)-1
    labels = []
    count = 0
    for i, size in enumerate(parts):
        group = []
        for vertex in range(size):
            for mask in range(1 << i):
                for sign in range(2 if include_signs and 0 < i < last else 1):
                    group.append((count, vertex, mask, sign))
                    count += 1
        labels.append(group)
    return labels, count


def tagged_clique_program(parts, edges):
    """Use k−1 early rejections; the weight-k count determines the clique count."""
    parts, edges = _instance(parts, edges)
    labels, count = _tagged_labels(parts)
    last = len(parts)-1
    layers = []
    for i in range(last):
        rows = []
        for site, vertex, _, sign in labels[i]:
            toggles = []
            for j in range(i+1, last+1):
                for later, other_vertex, mask, other_sign in labels[j]:
                    masked_nonedge = bool(mask >> i & 1) and (i, vertex, j, other_vertex) not in edges
                    if masked_nonedge ^ (i == 0 and bool(other_sign)):
                        toggles.append(later)
            rows.append((site, 1 ^ sign, toggles))
        layers.extend(_address_block(rows))
        _test_or_reject(layers)
    layers.extend(_require_one(site for site, _, _, _ in labels[last]))
    return count, tuple(layers), 0


def weight_coefficient(sites, degree, evaluate):
    """One exact rational diagonal evaluation; recover an integer Hamming layer."""
    if sites < 0 or not 0 <= degree <= sites:
        raise ValueError("invalid Hamming layer")
    base = 1 << (sites+1)
    # The reversed base expansion puts low Hamming weights at high digits.
    point = Fraction(1, base+1)
    integer = Fraction(evaluate(point)) * (base+1)**sites
    if integer.denominator != 1 or not 0 <= integer <= (base+1)**sites:
        raise ValueError("expected the exact diagonal of a Boolean decision")
    return (int(integer) // base**(sites-degree)) % base


def tagged_clique_count(parts, edges, evaluate):
    """Decode the count from evaluate(sites, program, start, diagonal_point)."""
    parts = tuple(parts)
    sites, program, start = tagged_clique_program(parts, edges)
    k = len(parts)
    coefficient = weight_coefficient(sites, k, lambda point: evaluate(sites, program, start, point))
    return _decode(parts, coefficient)


def _decode(parts, coefficient):
    factor = 1 << (comb(len(parts), 2)-1)
    quotient, remainder = divmod(coefficient, factor)
    count = quotient - prod(parts)
    if remainder or not 0 <= count <= prod(parts):
        raise ValueError("inconsistent clique coefficient")
    return count


def fair_tagged_program(parts, edges):
    """Encode the Hamming-slice count at the fair point by comparing two tags."""
    parts, edges = _instance(parts, edges)
    labels, selectors = _tagged_labels(parts, include_signs=False)
    layers = []
    reports = range(2*selectors, 2*selectors + 2*len(parts)-1)
    for i, group in enumerate(labels):
        first = []
        for site, vertex, _, _ in group:
            toggles = [selectors+site, reports[2*i]]
            for j in range(i+1, len(parts)):
                toggles.extend(other for other, w, mask, _ in labels[j]
                               if mask >> i & 1 and (i, vertex, j, w) not in edges)
            first.append((site, 1, toggles))
        layers.extend(_address_block(first))
        _test_or_reject(layers)
        if i+1 < len(parts):
            last = [(site, 1, (selectors+site, reports[2*i+1])) for site, _, _, _ in reversed(group)]
            layers.extend(_address_block(last))
            _test_or_reject(layers)
        else:
            layers.extend(_address_block([(site, 0, (selectors+site,)) for site, _, _, _ in reversed(group)]))
    layers.extend(_flip(site) for site in reports)
    layers.append(_constant_flip())  # Accept even parity.
    return reports.stop, tuple(layers), 0, selectors


def fair_tagged_clique_count(parts, edges, evaluate):
    """Make one exact homogeneous 1/2 query on an ordinary two-live-state program."""
    parts = tuple(parts)
    sites, program, start, selectors = fair_tagged_program(parts, edges)
    accepted = Fraction(evaluate(sites, program, start, Fraction(1, 2))) * (1 << sites)
    if accepted.denominator != 1 or not 0 <= accepted <= 1 << sites:
        raise ValueError("expected the exact fair acceptance probability")
    total = (1 << selectors)*prod((1 << (size << i))-1 for i, size in enumerate(parts))
    count, remainder = divmod(2*int(accepted)-total, 1 << (selectors+comb(len(parts), 2)))
    if remainder or not 0 <= count <= prod(parts):
        raise ValueError("inconsistent clique count")
    return count


def majority_clique_program(parts, edges):
    """Fair acceptance exceeds one half exactly for graphs with a colored clique."""
    sites, layers, start, _ = fair_tagged_program(parts, edges)
    balanced = []
    for layer in layers:
        # The fair program's only early branch is a constant rejection.
        balanced.append(tuple((sites, 2, 3) if (low, high) == (2, 2) else (name, low, high)
                              for name, low, high in layer))
    return sites+1, tuple(balanced), start
