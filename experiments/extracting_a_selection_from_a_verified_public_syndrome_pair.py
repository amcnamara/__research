"""Read a selection from the two physically verified endpoints of a public shift.

A tensor is the support of its symmetric binary entries, stored as sorted
tuples, one per multiset. Contractions use the actual field code. The caller
supplies the public compatible-record blocks and checks the returned selection.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from decode_affine_prism_by_all_incident_lines import read_bit
from field_anchors_for_incident_prism_lists import inverse
from near_uniform_protected_syndromes_by_affine_sampling import contraction


def checked_difference(layout, decoder, sigma, s):
    """The public two-call test, retaining just one repeated dense copy."""
    if len(s) != len(sigma) or len(s) != layout.size:
        raise ValueError("syndrome length")
    words = []
    for rhs in (s, bytearray(x ^ y for x, y in zip(s, sigma, strict=True))):
        result = read_bit(layout, rhs, decoder, on_verified=words.append)
        if result[1] != "verified":
            return None
    x, y = words
    return bytearray(x[j*layout.c.rep] ^ y[j*layout.c.rep]
                     for j in range(layout.c.size))


def left_inverse(bit_at, field, length, order, *, small_table=False):
    """Evaluate the left inverse using zero direction and argument zero.

    bit_at(i) reads dense coordinate i. The shortened two-mode control
    replaces (x,h) in the first mode by just a two-bit functional h.
    """
    q = field.q
    if order < 2 or not 1 <= length <= q:
        raise ValueError("invalid tensor shape")
    if small_table and (q, length, order) != (4, 2, 2):
        raise ValueError("only the archived four-symbol comparison")
    addresses = []
    seen = {}
    for x, h in product(range(q), repeat=2):
        v = field.form(x, h, length)
        while v:
            i = v.bit_length()-1
            if i not in seen:
                seen[i] = v
                addresses.append((x,h))
                break
            v ^= seen[i]
        if len(addresses) == length:
            break
    raw = tuple(inverse([field.form(x,h,length) for x,h in addresses], length))
    stride = q**(2*order+1-int(small_table))

    def encoded(indices):
        if small_table:
            pos = 1 << indices[0]
        else:
            pos = 0
            for i in indices[:-1]:
                x, h = addresses[i]
                pos = (pos*q+x)*q+h
        x, h = addresses[indices[-1]]
        return int(bit_at((pos*q+x)*stride+h))

    out = set()
    for idx in combinations_with_replacement(range(length), order):
        rows = [raw[i] for i in idx]
        if small_table:
            rows[0] = (idx[0],)
        if sum(map(encoded, product(*rows))) % 2:
            out.add(idx)
    return out


def power(table):
    """First-axis rank one, on a nonempty legal symmetric support."""
    columns = {}
    for entry in table:
        for i in set(entry):
            j = entry.index(i)
            tail = entry[:j]+entry[j+1:]
            columns[tail] = columns.get(tail, 0) | (1 << i)
    vectors = set(columns.values())
    return next(iter(vectors)) if len(vectors) == 1 else None


def forms(field, length):
    for x, h in product(range(field.q), repeat=2):
        yield field.form(x,h,length)


def weight(table, axis):
    """Exact product weight with an axis given as form -> multiplicity."""
    if not table:
        return 0
    if next(iter(table)) == ():
        return 1
    return sum(n*weight(contraction(table,l), axis) for l,n in axis.items())


def greedy(table, axis, trace=None):
    """For a legal tensor, give a selection or certify the dense lower bound.

    axis can be a lazy factory returning the form multiplicities. Only
    continuing children require scoring. A rank-one child already succeeds.
    """
    while table:
        a = power(table)
        if a is not None:
            return a
        if len(next(iter(table))) <= 2:
            break
        if callable(axis):
            axis = axis()
        small = None
        for form in axis:
            child = contraction(table, form)
            if not child:
                continue
            a = power(child)
            if a is not None:
                if trace is not None:
                    trace.append((form, None))
                return a
            cost = weight(child, axis)
            if small is None or cost < small[0]:
                small = cost, form, child
        if small is None:
            raise ValueError("axis does not separate a nonempty tensor")
        cost, form, table = small
        if trace is not None:
            trace.append((form, cost))
    return None


def verified_selection(layout, decoder, sigma, s, length, order, validate, *,
                       small_table=False):
    """Supply the public layout, verifier, shift, first address and record parser."""
    word = checked_difference(layout, decoder, sigma, s)
    if word is None:
        return None
    field = decoder.affine.field
    table = left_inverse(word.__getitem__, field, length, order, small_table=small_table)
    answer = greedy(table, lambda: Counter(forms(field, length)))
    if answer is None or not validate(answer):
        return None
    return answer
