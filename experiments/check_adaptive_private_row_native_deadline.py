"""Replay the full cold-start loss deadline using adaptive private-row bounds."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from adaptive_private_rows_in_the_cold_scan import LOWER, UPPER
from check_cold_cycle_clock_game import ETA, SCALE, poisson, slab
from selector_votes_after_pin_reversal import mean, minimum_quadratic


GRID = (1, F(999, 1000), F(63, 64), F(31, 32), F(15, 16), F(7, 8), F(6, 7), F(5, 6),
        F(4, 5), F(3, 4), F(2, 3), F(1, 2), F(1, 3), F(1, 4), F(1, 5), F(3, 16),
        F(7, 40), F(17, 100), F(1, 6), F(33, 200), F(4, 25), F(3, 20), F(1, 7),
        F(2, 15), F(1, 8), F(1, 9), F(1, 10), F(1, 12), F(1, 15), F(1, 19),
        F(1, 22), F(1, 24), F(1, 26), F(1, 28))


@lru_cache(None)
def bands(left, right):
    qrange = 1-left, 1-right
    out = []
    for p, m in product(range(8), repeat=2):
        if p+m == 0:
            out.append((1, 1))
            continue
        low = minimum_quadratic(lambda q: (p-m)*mean(q), qrange)
        high = -minimum_quadratic(lambda q: (m-p)*mean(q), qrange)
        low -= (p+m)*ETA + p*LOWER + m*UPPER
        high += (p+m)*ETA + p*UPPER + m*LOWER
        out.append((2 if low > ETA else int(low >= 0),
                    0 if high < -ETA else 1 if high <= 0 else 2))
    return out


def check_votes():
    early = F(1, 72), F(41, 50)
    late = F(127, 150), F(1)
    least = min(minimum_quadratic(mean, early), minimum_quadratic(lambda q: -mean(q), late))
    # At a strict vote the repair-minus-spoil count has magnitude >=2J-2.
    # Its coefficient grows after J=3.
    assert 2*least > 8*(max(UPPER, LOWER)+ETA)
    assert 4*least-29*(max(UPPER, LOWER)+ETA) > F(1, 1000)
    assert F(169000*3500, 2)*ETA**2 > 73
    return least


def integrated_five_untouched(lo, hi, denominator_power):
    total = F(0)
    for k in range(5, 9):
        for j in range(9-k):
            power = k+j-denominator_power+1
            coefficient = comb(8, k)*comb(8-k, j)*(-1)**j
            total += F(coefficient, power)*(hi**power-lo**power)
    return total


def check_excursions():
    early = integrated_five_untouched(F(1, 2), F(71, 72), 2)/2
    reversion = (F(50, 9)-F(72, 71))*integrated_five_untouched(F(1, 10), F(23, 150), 1)/10
    assert early > F(356, 1000) and reversion > F(267, 10**6)
    return early, reversion


def check_deadline():
    ends = (24, 28)
    data = ["0", str(len(ends))]
    for end in ends:
        grid = [F(x) for x in GRID if x >= F(1, end)]
        assert grid[-1] == F(1, end) and all(l > r for l, r in zip(grid, grid[1:]))
        data.append(str(len(grid)-1))
        for l, r in zip(grid, grid[1:]):
            data.append(slab(False, bands(l, r), poisson(l, r)))
    with TemporaryDirectory() as directory:
        binary = Path(directory)/"game"
        cpp = Path(__file__).with_name("cold_cycle_clock_game.cpp")
        run(["c++", "-std=c++17", "-O3", str(cpp), "-o", str(binary)], check=True)
        out = check_output([str(binary)], input="\n".join(data)+"\n", text=True)
    rows = [tuple(map(int, line.split())) for line in out.splitlines()]
    assert rows == [(327730, 196136, 349435), (217957, 132198, 232824)]
    for start, end, row in zip(ends, (28, 30), rows):
        surviving = F(sum(row), 3*SCALE)*F(start, end)**3
        assert surviving > F(1, 7000)+F(1, 1000000)
        print("unrestricted selectors", start, end, "surviving millionths", int(10**6*surviving))


if __name__ == "__main__":
    print("minimum raw mean magnitude in the strict-vote intervals", check_votes())
    print("active and subsequently reverting clock certificates",
          [float(x) for x in check_excursions()])
    check_deadline()
