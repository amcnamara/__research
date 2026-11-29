"""Exact rate certificates and literal oracle phases for a partially read pivot shore."""

from collections import Counter, deque
from fractions import Fraction as F
from math import comb
from random import Random


def log_interval(value, terms=18):
    """Rational natural-log bounds by the odd-power series around one."""
    y = (value-1)/(value+1)
    partial = sum(2*y**(2*j+1)/(2*j+1) for j in range(terms))
    tail = 2*abs(y)**(2*terms+1)/((2*terms+1)*(1-y*y))
    return partial-tail, partial+tail


def binary_rate_lower(degree, query_fraction, *, character_weight=None):
    t = F(47, 50)
    base = (1+((1+t)/2)**15)/2
    logt, _ = log_interval(t)
    _, logb = log_interval(base)
    _, logtwo = log_interval(F(2))
    remaining = 1-query_fraction/2 if character_weight is None else 1
    exponent = F(45, 16)*logt - remaining*logb
    if character_weight is not None:
        x = F(1, 2**character_weight)
        enumerator = 2*(1+x)**30 - 1 + x*x
        exponent -= log_interval(enumerator)[1]
        exponent -= query_fraction*character_weight*logtwo
    assert exponent > 0
    return exponent/logtwo - F(60, degree)


def frequency_cost(rows):
    """Independent breadth-first search on the hidden pivot and row-mask bits."""
    high = 1 << rows
    steps = [label for j in range(rows) for label in (1 << j, (1 << j) | high)]
    distance = {0: 0}
    todo = deque([0])
    while todo:
        state = todo.popleft()
        for mask in steps:
            other = state ^ mask
            if other not in distance:
                distance[other] = 1+distance[state]
                todo.append(other)
    hist = Counter(distance.values())
    expected = Counter({i: 2*comb(rows, i) for i in range(1, rows+1)})
    expected.update((0, 2))
    assert hist == expected
    return len(distance)


def transform(amplitudes):
    data = list(amplitudes)
    stride = 1
    while stride < len(data):
        for base in range(0, len(data), 2*stride):
            for i in range(base, base+stride):
                left, right = data[i], data[i+stride]
                data[i], data[i+stride] = left+right, left-right
        stride *= 2
    return data


def phase_control(size):
    """Two occurrence-sign queries per selected row, with rational product amplitudes."""
    # 15^2 + 112^2 = 113^2. The full tensor's error probability is below 3/8.
    assert 8*15*112 > 113**2 and 50*15**2 < 113**2
    tested = 0
    for hidden in range(1 << size):
        for row_pads in range(1 << size):
            # On the public zero exterior, choose the positive pivot row (n_p=0).
            left = row_pads
            right = row_pads ^ hidden ^ ((1 << size)-1)
            amplitudes = []
            for mask in range(1 << size):
                signs_read = (mask & left).bit_count() + (mask & right).bit_count()
                correction = mask.bit_count()
                phase = (-1)**((signs_read+correction) % 2)
                assert phase == (-1)**((mask & hidden).bit_count() % 2)
                weight = mask.bit_count()
                amplitudes.append(phase * 15**weight * 112**(size-weight))
                tested += 1
            exact = transform(amplitudes)
            for guess, value in enumerate(exact):
                errors = (guess ^ hidden).bit_count()
                assert value == (112+15)**(size-errors)*(112-15)**errors
            for cap in (0, size//2, size):
                truncated = [x if i.bit_count() <= cap else 0 for i, x in enumerate(amplitudes)]
                measured = transform(truncated)
                assert sum(x*x for x in measured) == (1 << size)*sum(x*x for x in truncated)
    return tested


def printed_readout():
    from check_boolean_formulas_in_one_quaternary_tree import native_scores, score
    from check_partial_sign_reads_at_balanced_pivots import planted_rows

    # With P=50 and cutoff one, this state uses two coherent sign queries.
    size = 50
    rng = Random(615)
    rows = []
    recovered = 0
    for p in range(size):
        secret = rng.getrandbits(31)
        star = planted_rows(15, 0, secret)
        first = star[0]
        hidden = int(first[1] < 0) ^ int(first[2] < 0) ^ 1
        assert hidden == (secret & 1)
        recovered |= hidden << p
        for row in star:
            names = (p+1, size+abs(row[1])-1, size+abs(row[2])-1)
            rows.append(tuple(-name if old < 0 else name for name, old in zip(names, row)))
    assert score(rows, recovered, size+60) == 0
    # The Walsh amplitude at an output at distance e is proportional to
    # 112 + 15(P-2e). The value is identical on its Hamming sphere.
    weights = [comb(size, e)*(112+15*(size-2*e))**2 for e in range(size+1)]
    assert sum(weights) == (1 << size)*(112**2+size*15**2)
    examples = {}
    passes = 0
    for _ in range(96):
        rank = rng.randrange(sum(weights))
        for errors, weight in enumerate(weights):
            if rank < weight:
                break
            rank -= weight
        flip = sum(1 << p for p in rng.sample(range(size), errors))
        word = recovered ^ flip
        failed = score(rows, word, size+60)
        passed = 32*failed < 3*len(rows)
        passes += passed
        examples.setdefault(passed, (word, failed))
    assert len(examples) == 2
    microscopic = sum(native_scores(rows, word, failed) for word, failed in examples.values())
    return passes, [examples[flag][1] for flag in (True, False)], microscopic


if __name__ == "__main__":
    cases = ((1457, F(0), None), (1700, F(1,25), None),
             (1457, F(1,2**22), 26), (1700, F(1,4096), 16))
    floors = [int(10**9*binary_rate_lower(degree, fraction, character_weight=weight))
              for degree, fraction, weight in cases]
    assert floors[0] > 8000 and floors[1] > 40000 and min(floors[2:]) > 0
    print("Certified net exponent floors in billionths of a bit per pivot", floors)
    print("Hidden Walsh frequencies by exact sign-read distance", sum(frequency_cost(n) for n in range(1,10)))
    print("Actual corrected pair-sign phases", sum(phase_control(n) for n in range(1,6)))
    print("50-pivot truncated state: passes in 96 draws, two losses, physical rows", printed_readout())
