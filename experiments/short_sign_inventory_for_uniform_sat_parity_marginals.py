"""Certify one-sided, all-free SAT prices for a binary linear inventory of right signs."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random

from visible_sharing import kernel_basis


@lru_cache(maxsize=None)
def bank_tail(width, mask_weight, vulnerable):
    """Unnormalized signed binomial tails on vulnerable sites, padded to the bank size."""
    coeff = [0] * (width + 1)
    for selected in range(mask_weight + 1):
        for other in range(vulnerable - mask_weight + 1):
            coeff[selected + other] += ((-1)**selected * comb(mask_weight, selected)
                                        * comb(vulnerable - mask_weight, other))
    return tuple(sum(coeff[k:]) for k in range(1, width + 1))


def mean_absolute_coefficients(width):
    """Two arrays of exact coefficients in units of 2^-(4*width-1), one per X parity."""
    weights = ({}, {})
    for a in range(width + 1):
        for b in range(width + 1):
            total = [0, 0]
            for k in range(a, width + 1):
                left = bank_tail(width, a, k)
                for l in range(b, width + 1):
                    right = bank_tail(width, b, l)
                    absolute = abs(sum(s * t for s, t in zip(left, right, strict=True)))
                    count = comb(width - a, k - a) * comb(width - b, l - b)
                    total[(k + l) % 2] += absolute * count * 2**(2*width-k-l)
            for p in (0, 1):
                weights[p][a, b] = total[p]
    return weights


def systematic_generators(size, rank, seed):
    rng = Random(seed)
    return tuple((1 << i) | (rng.getrandbits(size - rank) << rank) for i in range(rank))


def span(basis):
    """Enumerate all binary combinations in Gray order, including zero."""
    value = 0
    yield value
    for i in range(1, 1 << len(basis)):
        value ^= basis[(i & -i).bit_length() - 1]
        yield value


def dual_histogram(width, generators):
    size = 2 * width
    if any(g < 0 or g >> size for g in generators):
        raise ValueError("a sign mask exceeds the two banks")
    dual = kernel_basis(generators, size)
    half = (1 << width) - 1
    return Counter(((word & half).bit_count(), (word >> width).bit_count()) for word in span(dual))


def certified_prices(width, weights, histogram):
    denominator = 2**(4*width - 1)
    return tuple(Fraction(w[0, 0] - sum(count * w[key] for key, count in histogram.items()
                                        if key != (0, 0)), denominator) for w in weights)


def packed_code_words(filename, incoming):
    """Identify the signed inventory and emit the incoming and pure-cover words on its bytes."""
    import numpy as np
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    native = PackedNative(filename)
    stars = native.ordinary.reshape(-1, 30, 3)
    scopes = np.sort(np.abs(stars[:, :, 1:]).reshape(-1, 60), axis=1)
    types, where, counts = np.unique(scopes, axis=0, return_inverse=True, return_counts=True)
    main = int(np.argmax(counts))
    if sum(counts != 1) != 1 or len(types) != 5:
        raise ValueError("expected a repeated free scope and four distinct frame scopes")
    scopes = [set(map(int, record)) for record in types]
    names = set.union(*scopes)
    if set(incoming) != names or any(bit not in (0, 1) for bit in incoming.values()):
        raise ValueError("the incoming named exterior must supply exactly the received sites")
    first_center = min(names)
    pins = set.union(*(scope for scope in scopes if first_center in scope))
    free = scopes[main]
    bridges = [s for s in scopes if s & free and s != free]
    if (pins & free or len(pins) != 90 or pins | free != names or len(bridges) != 1
            or len(bridges[0] & free) != 30):
        raise ValueError("the measured frame must distinguish the two free shores")
    left_names = free & bridges[0]
    observed = Counter()
    reference = None
    for star in stars[np.ravel(where) == main]:
        bank = []
        for pivot, x, y in star.tolist():
            if abs(x) not in left_names:
                x, y = y, x
            if abs(x) not in left_names or abs(y) in left_names:
                raise ValueError("a row must match the two inferred shores")
            bank.append((pivot < 0, abs(x), x < 0, abs(y), y < 0))
        bank.sort()
        frame = tuple(row[:4] for row in bank)
        if reference is None:
            reference = frame
        elif frame != reference:
            raise ValueError("the signed first bank or unsigned pairing changed")
        observed[sum(int(row[4]) << i for i, row in enumerate(bank))] += 1
    base = next(iter(observed))
    shifts = tuple(s ^ base for s in observed)
    dim = 30 - len(kernel_basis(shifts, 30))
    if len(observed) != 1 << dim or len(set(observed.values())) != 1:
        raise ValueError("the equally weighted right signs must form an affine subspace")
    dual = dual_histogram(15, shifts)
    lower = certified_prices(15, mean_absolute_coefficients(15), dual)
    pure = dict(incoming)
    for _, name, negative, _ in reference:
        pure[name] = int(not negative)
    p = sum(pure[i] ^ incoming[i] for i in left_names) % 2
    if p:
        pure[min(left_names)] ^= 1
    words, scores = zip(*(native.word(word, 0) for word in (incoming, pure)), strict=True)
    return native, dim, lower, p, tuple(words), tuple(scores)
