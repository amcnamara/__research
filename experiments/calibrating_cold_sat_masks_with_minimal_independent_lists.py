"""Calibrate stable unsigned-mask tags using shortest necessary independent prefixes."""

from fractions import Fraction
from functools import cache
from itertools import islice

from calibrating_signed_offsets_for_a_cold_sat_prefix import _majority
from overlapping_matching_error_patches import dependencies, indices


def take_bits(mask, count):
    return sum(1 << i for i in islice(indices(mask), count))


def odd_mask_circuit(universe, width=60):
    """An odd dependency of minimum cardinality on at least width+1 named sites."""
    sites = universe.bit_count()
    if width < 4 or width % 2 or sites <= width or universe < 0:
        raise ValueError("expected an even width >=4 and more available sites than the width")
    half = width//2
    if sites >= 3*half:
        first = take_bits(universe, half)
        second = take_bits(universe ^ first, half)
        third = take_bits(universe ^ first ^ second, half)
        return first | second, first | third, second | third
    missing = sites-width
    length = next(g for g in range(3, width+2, 2) if g*missing >= sites)
    shared = take_bits(universe, (length*missing-sites)//2)
    rest = universe ^ shared
    rows = []
    for j in range(length):
        common = shared if j < 3 else 0
        private = take_bits(rest, missing-common.bit_count())
        rest ^= private
        rows.append(universe ^ (common | private))
    assert not rest
    return tuple(rows)


def calibration_blueprint(masks, universe=None, *, width=60):
    """Give each requested mask's correction as an XOR of unordered circuit syndromes.

    The correction differs from the true tag by one common site gauge. A circuit
    can use any of its masks as the unsigned mark, with the others labelled zero.
    The caller may supply extra existing names in universe; the default is the union.
    """
    masks = tuple(dict.fromkeys(masks))
    if width < 4 or width % 2 or any(v <= 0 or v.bit_count() != width for v in masks):
        raise ValueError("expected proper masks of one even width >=4")
    used = 0
    for v in masks:
        used |= v
    if universe is None:
        universe = used
    if universe < 0 or used & ~universe:
        raise ValueError("a requested mask uses an unavailable name")
    if not masks or universe.bit_count() == width:
        return {v: frozenset() for v in masks}

    half = width // 2
    triangles = universe.bit_count() >= 3*half
    odd = odd_mask_circuit(universe, width)
    base = odd[0]
    pivot = base & -base
    extra = take_bits(universe ^ base, 1)

    def contrast(i, j, first, second):
        # Return f(first+i)+f(first+j)+f(second+i)+f(second+j).
        if first == second:
            return set()
        if not triangles:
            return {tuple(sorted((first | i, first | j, second | i, second | j)))}
        proofs = set()
        while first != second:
            remove = take_bits(first & ~second, half-1)
            add = take_bits(second & ~first, remove.bit_count())
            other = (first ^ remove) | add
            support = first | other | i | j
            support |= take_bits(universe ^ support, 3*half-support.bit_count())
            left = support ^ (first | i | j)
            right = support ^ (other | i | j)
            buffer = take_bits(support & ~(left | right | i | j), half-1)
            for context in (left, right):
                last = support ^ (context | buffer | i | j)
                for a, b in ((i, j), (j, i)):
                    triangle = (support ^ (context | a), support ^ (buffer | b), support ^ last)
                    proofs.symmetric_difference_update((tuple(sorted(triangle)),))
            first = other
        return proofs

    @cache
    def relative(row):
        proofs = set()
        current = base
        for old, new in zip(indices(base & ~row), indices(row & ~base), strict=True):
            i, j = 1 << old, 1 << new
            context = current ^ i
            proofs ^= contrast(i, j, context, base ^ i)
            if i != pivot and j != extra:
                common = base ^ i ^ pivot
                proofs ^= contrast(i, pivot, common | j, common | extra)
            current = context | j
        return frozenset(proofs)

    offset = {tuple(sorted(odd))}
    for row in odd:
        offset ^= relative(row)
    return {v: relative(v) ^ offset for v in masks}


def corrected_cold_mask_bit(records, marked, draw, rng, *, universe=None, failure_bits=10):
    """One corrected fixed-weight read, with fresh calibration bits at error <=1/16."""
    records = tuple(records)
    masks = [row for row, _ in records] + [marked]
    if (any(row <= 0 or row.bit_count() != 60 for row in masks)
            or any(bit not in (0, 1) for _, bit in records) or failure_bits < 1):
        raise ValueError("expected signed sixty-site records and positive confidence")
    if universe is not None and (universe < 0 or any(row & ~universe for row in masks)):
        raise ValueError("a requested mask uses an unavailable name")
    relations = dependencies(masks)
    if not relations or not relations[-1] & (1 << len(records)):
        return rng.randrange(2)
    blueprint = calibration_blueprint(masks, universe)
    circuits = sorted(set().union(*blueprint.values()))
    reads = 1 + 16*(failure_bits + (max(1, len(circuits))-1).bit_length())
    word = {}
    weight = Fraction(1, 256)
    for circuit in circuits:
        prior = tuple((v, 0) for v in circuit[:-1])
        word[circuit] = _majority(draw, prior, circuit[-1], weight, rng, reads)
    tags = {row: sum(word[c] for c in needed)%2 for row, needed in blueprint.items()}
    prior = tuple((row, rhs ^ tags[row]) for row, rhs in records)
    return draw(prior, marked, weight, rng) ^ tags[marked]
