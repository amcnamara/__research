"""Compute native conditional means after revealing a quotient of the retained kernel."""

from collections import Counter
from fractions import Fraction
from itertools import chain, combinations

from forest_phase_characters import basis
from native_affine_component_exposures import minimized_loss
from shared_quantum_phases import homogeneous_kernel, linear_combination


def kernel_phases(width, rows, max_support=2):
    """Split the homogeneous kernel into short moves and a minimum-size complement."""
    rows = tuple(rows)
    if width < 0 or max_support < 0 or any(not 0 <= row < 1 << width for row in rows):
        raise ValueError("invalid support bound or exterior row")
    columns = [0]*width
    for i, row in enumerate(rows):
        rest = row
        while rest:
            bit = rest & -rest
            columns[bit.bit_length()-1] |= 1 << i
            rest ^= bit
    short = []
    previous = {}
    for i, column in enumerate(columns):
        if column == 0 and max_support >= 1:
            short.append(1 << i)
        elif column and column in previous and max_support >= 2:
            short.append((1 << i) | (1 << previous[column]))
        previous[column] = i
    if max_support > 2:
        candidates = (sum(1 << i for i in support)
                      for size in range(3, min(max_support,width)+1)
                      for support in combinations(range(width), size))
        short = basis(chain(short, (v for v in candidates if all((v & row).bit_count()%2 == 0
                                                                  for row in rows))))
    extended = basis(chain(short, homogeneous_kernel(width,rows)))
    return tuple(short), tuple(extended[len(short):])


def _bank_count_law(group, origin, forms):
    # Project the fair residual seed onto at most two bits per row. Independent
    # projected directions enumerate each attainable local word exactly once.
    packed = 0
    changes = {}
    for j, (_, pair) in enumerate(group):
        for pos, literal in enumerate(pair):
            i = abs(literal)-1
            output = 1 << (2*j+pos)
            if ((origin >> i) & 1) ^ (literal < 0):
                packed |= output
            seed_bits = forms.get(i, 0)
            while seed_bits:
                bit = seed_bits & -seed_bits
                changes[bit] = changes.get(bit, 0) | output
                seed_bits ^= bit
    moves = basis(changes.values())
    counts = Counter()
    value = packed
    for index in range(1 << len(moves)):
        if index:
            value ^= moves[(index & -index).bit_length()-1]
        hits = [0, 0]
        for j, (side, _) in enumerate(group):
            hits[side] += value >> (2*j) & 3 == 0
        counts[tuple(hits)] += 1
    return counts


def native_mean(banks, origin, moves):
    """Exact mean of the optimized ordinary loss on a uniformly generated affine space."""
    forms = {}
    for j, mask in enumerate(moves):
        while mask:
            bit = mask & -mask
            i = bit.bit_length()-1
            forms[i] = forms.get(i, 0) | (1 << j)
            mask ^= bit
    answer = Fraction()
    for star in banks:
        groups = []
        for side, pairs in enumerate(star):
            for pair in pairs:
                support = forms.get(abs(pair[0])-1,0) | forms.get(abs(pair[1])-1,0)
                records = [(side, pair)]
                retained = []
                for earlier, group in groups:
                    if support & earlier:
                        support |= earlier
                        records.extend(group)
                    else:
                        retained.append((earlier, group))
                groups = [*retained, (support, records)]
        law = {(0, 0): 1}
        for _, group in groups:
            part = _bank_count_law(group, origin, forms)
            new = Counter()
            for (p, q), n in law.items():
                for (a, b), m in part.items():
                    new[p+a, q+b] += n*m
            law = new
        answer += Fraction(sum(min(a,b)*n for (a,b),n in law.items()), sum(law.values()))
    return answer


def sector_means(banks, base, short, shared):
    """Enumerate the equal-mass quotient sectors. The supplied base must satisfy the rows."""
    for choice in range(1 << len(shared)):
        origin = base ^ linear_combination(shared, choice)
        yield choice, origin, native_mean(banks, origin, short)


def word_at_mean(banks, origin, moves):
    """Return a word in this sector with loss at most its exact initial mean."""
    moves = tuple(moves)
    mean = native_mean(banks, origin, moves)
    for i, step in enumerate(moves):
        if minimized_loss(banks, origin) <= mean:
            break
        without = native_mean(banks, origin, moves[i+1:])
        if without <= mean:
            mean = without
        else:
            origin ^= step
            mean = 2*mean-without
    return origin
