"""Exact binary coins and gate counts for simultaneous crossing-class guesses."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


@dataclass(frozen=True)
class Boost:
    k: int
    W_calls: int
    main_steps: int
    coin_bits: int
    high_cells: int
    low_cells: int
    mode: str


def compile_boost(k):
    """An exact unitary normalization with no rotations outside the binary gate set."""
    if k < 0:
        raise ValueError("negative width")
    if k == 0:
        return Boost(k, 1, 0, 0, 0, 0, "identity")
    if k == 1:
        return Boost(k, 3, 0, 0, 0, 0, "two i phases")
    if k == 2:
        return Boost(k, 3, 0, 0, 0, 0, "one Grover round")
    if k <= 6:
        return Boost(k, 3**((k+1)//2), 0, 0, 0, 0, "groups of at most two")

    # After j ordinary reflections the good vector is scaled by
    # sin((2j+1)theta)/sin(theta), a dyadic number when sin^2(theta)=2^-k.
    d = 1 << k
    p = Q(1, d)
    prev = Q(-1)
    now = Q(1)
    j = 0
    while 2*now*now < d:
        prev, now = now, (2-4*p)*now-prev
        j += 1
    high = p*now*now
    assert Q(1, 2) <= high <= 1
    # Mix a j-step branch with an ordinary branch and unconditionally fail elsewhere.
    primary = Q(d//high, 4*d)
    residual = d*(Q(1, 4)-primary*high)
    assert 0 <= primary <= Q(1, 2) and 0 <= residual <= Q(1, 4)
    assert primary*high+residual*p == Q(1, 4)
    den = max(primary.denominator, residual.denominator)
    assert den & (den-1) == 0
    bits = den.bit_length()-1
    assert bits <= (2*j+2)*k+2
    assert j <= 1+isqrt(d)
    return Boost(k, 3*(2*j+1), j, bits, int(den*primary), int(den*residual), "dyadic")


def replay(spec):
    """Recompute signed good and bad coefficients by literal two-axis reflections."""
    d = 1 << spec.k
    a, b = Q(1), Q(1)
    for _ in range(spec.main_steps):
        avg = (-a+(d-1)*b)/d
        a, b = 2*avg+a, 2*avg-b
        assert a*a+(d-1)*b*b == d
    assert a > 0 and a*a*2 >= d
    den = 1 << spec.coin_bits
    before = (spec.high_cells*a*a+spec.low_cells)/(d*den)
    assert before == Q(1, 4)
    # One more exact round. Coefficients here are relative to the original
    # accepted and discarded components of the mixed preparation.
    center = 1-2*before
    assert (2*center+1, 2*center-1) == (2, 0)
    assert 4*before == 1


def depths(n, width):
    """Cost against a common W, W† pair. These counts exclude cheap local arithmetic."""
    factor = compile_boost(width).W_calls
    counts = [0, 1]
    for i in range(2, n+1):
        counts.append(factor*(counts[i//2]+counts[(i+1)//2]))
    return counts[-1]


def fixed_cuts(schedule):
    """Each box has a fixed opening position and a strictly later choice."""
    opens = {}
    arcs = []
    for place, event in enumerate(schedule):
        if event > 0:
            opens[event] = place
        else:
            arcs.append((opens.pop(-event), place))
    assert not opens

    def split(first, last, active):
        if last-first == 1:
            return 1, 0
        mid = (first+last)//2
        left = [(a,b) for a,b in active if b < mid]
        right = [(a,b) for a,b in active if a >= mid]
        m = len(active)-len(left)-len(right)
        x, u = split(first, mid, left)
        y, v = split(mid, last, right)
        return (x+y)*compile_boost(m).W_calls, m+max(u, v)
    return split(0, len(schedule), arcs)


def chain(m):
    return [1]+[value for i in range(2, m+1) for value in (i, -(i-1))]+[-m]


if __name__ == "__main__":
    for size in range(7, 21):
        r = compile_boost(size)
        replay(r)
        if size in (7, 8, 12, 16, 20):
            print("Width, full computations, Grover rounds, fair bits", size, r.W_calls,
                  r.main_steps, r.coin_bits)
    for m in (2, 3, 8, 16, 64, 512, 2048):
        a, b = fixed_cuts(chain(m))
        uniform = depths(2*m, 2)
        assert a <= uniform and b <= 2*(2*m-1).bit_length()
        if not m & (m-1):
            assert uniform == 6**((2*m).bit_length()-1)
        print("Files, fixed copies, crossed along path, cap-two copies, joint inverse success",
              m, a, b, uniform, f"2^{m}")
