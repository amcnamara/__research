"""Certify native-loss and recent-selector bounds using standard Python and C++17."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from correlated_bond_information import log_bounds
from native_loss_after_pin_reversal import trailing_rows
from selector_votes_after_pin_reversal import mean, minimum_quadratic, offsets, work_false

SCALE = 1 << 30
ETA = F(1, 2000)
EARLY_GRID = (F(1), F(63, 64), F(7, 8), F(2, 3), F(1, 3), F(1, 4),
              F(1, 5), F(1, 7), F(1, 10))
FREE_ENDS = (19, 22)
PASSIVE_ENDS = (24, 26, 29, 33, 40, 55, 90)


def literal_mask(origin, word, outside):
    """Read the independently printed guard clauses and native order on a 12-cycle."""
    center = 3 + origin
    raw = {center + i: word >> i & 1 for i in range(3)}
    raw.update({center + i: outside >> k & 1 for k, i in enumerate((-2, -1, 3, 4))})
    mask = 0
    clauses = trailing_rows(12)[center-2:center+3]
    for k, (first, tail1, tail2) in enumerate(clauses):
        gate, host = word >> (3+k) & 1, word >> (8+k) & 1
        for row in work_false(host, "clause", raw[first], gate, 0):
            mask |= 1 << (5*k + row-1)
        if gate and not (raw[tail1] or raw[tail2]):
            mask |= 1 << (5*k+4)
    for i in range(3):
        if work_false(word >> (13+i) & 1, "pin", raw[center+i], 0, 0):
            mask |= 1 << (25+i)
    return mask


@lru_cache(maxsize=None)
def rate_bands(left, right):
    q_range = (1-left, 1-right)
    rates = []
    for p, m in product(range(8), repeat=2):
        if p + m == 0:
            rates.append((1, 1))
            continue

        def lower(q):
            high, low = offsets(q)
            return (p-m)*mean(q) - p*low - m*high - (p+m)*ETA

        def upper(q):
            high, low = offsets(q)
            return (p-m)*mean(q) + p*high + m*low + (p+m)*ETA

        lo = minimum_quadratic(lower, q_range)
        hi = -minimum_quadratic(lambda q: -upper(q), q_range)
        first = 2 if lo > ETA else int(lo >= 0)
        last = 0 if hi < -ETA else 1 if hi <= 0 else 2
        assert first <= last
        rates.append((first, last))
    return rates


@lru_cache(maxsize=None)
def poisson(left, right):
    intensity = 16*log_bounds(left/right)[0]
    term = (right/left)**16
    weights = []
    for k in range(65):
        weights.append(int(term*SCALE))
        term *= intensity/(k+1)
    assert 0 < sum(weights) <= SCALE
    while not weights[-1]:
        weights.pop()
    return weights


def slab(passive, rates, weights):
    return ' '.join(map(str, [int(passive), len(weights),
                              *(n for pair in rates for n in pair), *weights]))


def case(end, passive):
    late_grid = (16, 24, 32, 50, 80, 160) if passive else (20,)
    grid = [z for z in (*EARLY_GRID, *(F(1, k) for k in late_grid)) if z > F(1, end)]
    grid.append(F(1, end))
    return [slab(passive and left <= F(1, 16), rate_bands(left, right),
                 poisson(left, right)) for left, right in zip(grid, grid[1:])]


def run_game():
    rng = Random(325)
    words = [0, 65535, *(1 << bit for bit in range(16)),
             *(rng.randrange(1 << 16) for _ in range(119))]
    tests = [(r, word, outside, literal_mask(r, word, outside))
             for r, word, outside in product(range(3), words, range(16))]
    lines = [str(len(tests)), *(' '.join(map(str, test)) for test in tests)]

    # For fair raw refreshes every nonempty Walsh character survives exactly when
    # its coordinates were missed. Verify the Bellman powers and successive slabs.
    fair = [(1, 1)]*64
    controls = [(1,), (3,), (2, 3), (1, 2, 3)]
    cases = [[slab(False, fair, [0]*j + [SCALE]) for j in jumps] for jumps in controls]
    specs = [(d, False) for d in FREE_ENDS] + [(d, True) for d in PASSIVE_ENDS]
    cases += [case(d, passive) for d, passive in specs]
    lines.append(str(len(cases)))
    for slabs in cases:
        lines.extend([str(len(slabs)), *slabs])

    with TemporaryDirectory() as directory:
        program = Path(directory)/'clock_game'
        source = Path(__file__).with_name('cold_cycle_clock_game.cpp')
        run(['c++', '-std=c++17', '-O3', str(source), '-o', str(program)], check=True)
        rows = check_output([str(program)], input='\n'.join(lines)+'\n', text=True)
    values = [tuple(map(int, row.split())) for row in rows.splitlines()]
    assert len(values) == len(cases) and all(len(row) == 3 for row in values)
    for jumps, row in zip(controls, values):
        expected = sum(F(comb(3, k), 8)*F(16-k, 16)**sum(jumps) for k in range(4))
        assert row == (SCALE*expected,)*3
    print(f'{len(tests)} independently printed row masks, 12582912 directed flip counts,'
          f' {len(controls)} exact clock controls')
    return dict(zip(specs, values[len(controls):]))


def main():
    results = run_game()
    slack = F(1, 1000000)
    for passive, ends, last, floor in [(False, FREE_ENDS, 24, F(1, 7000)),
                                      (True, PASSIVE_ENDS, 250, F(3, 20000))]:
        if not passive:
            assert F(1, ends[0]**3) > floor + slack
        for start, stop in zip(ends, (*ends[1:], last)):
            row = results[start, passive]
            bound = F(sum(row), 3*SCALE)*F(start, stop)**3
            assert bound > floor + slack
            print(f'{"passive" if passive else "free"} {start:2d} to {stop:3d}:'
                  f' {row}, surviving millionths {int(10**6*bound)}')
    assert minimum_quadratic(lambda q: -mean(q)-offsets(q)[0],
                             (F(15, 16), F(1))) > F(3, 50) + ETA
    assert F(3, 5)**16 > F(3, 20000) + slack
    assert F(31, 32)**16 - F(1, 7000) - slack > F(3, 5)
    assert F(169000*3500)*ETA**2/2 > 73
    assert F(169000*3500)*ETA/342 > 800
    print('Both rolling-window bounds and original-strength margins passed.')


if __name__ == '__main__':
    main()
