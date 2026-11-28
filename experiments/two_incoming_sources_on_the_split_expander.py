"""Rational lower bounds for a native Q site's first extra pulse from its two P parents."""

from fractions import Fraction as F
from math import factorial

from surviving_q_outlets_in_the_split_walk import comparison_rows


SCALE = 1 << 40
GRID = 32
INITIAL = 50


def exp_bounds(x):
    """Alternating enclosures of exp(-x) for 0 <= x <= 1."""
    assert 0 <= x <= 1
    lower = sum((-x)**j/factorial(j) for j in range(10))
    return lower, lower+x**10/factorial(10)


def round_down(value):
    return value.numerator*SCALE//value.denominator


def round_up(value):
    return -round_down(-value)


def poisson_weights(grid):
    x = F(16, 3*grid)
    q = exp_bounds(x)[0]
    out = []
    for j in range(10):
        out.append(round_down(q))
        q *= x/(j+1)
    return out


def stochastic_step(values, rates, weights):
    """Substochastic fixed-point enclosure, also valid for the transposed kernel."""
    term = values
    total = [weights[0]*v for v in term]
    for q in weights[1:]:
        if not q:
            break
        term = [sum(w*term[j] for j, w in row)//16 for row in rates]
        for i, x in enumerate(term):
            total[i] += q*x
    return [x//SCALE for x in total]


def donor_rates(grid, steps):
    """Lower first-arrival densities for each one of four disjoint donor streams."""
    lower, upper = exp_bounds(F(1, 3*grid))
    lo_step, hi_step = round_down(lower), round_up(upper)
    lo, hi = SCALE, SCALE
    for _ in range(steps):
        lo_next, hi_next = lo*lo_step//SCALE, -((-hi*hi_step)//SCALE)
        a, b = F(lo_next, SCALE), F(hi_next, SCALE)
        live_late = (1+a**4)/2
        late_rate = F(2, 3)*a**4
        live_early = F(5, 6)+F(2, 3)*a**3-b**4/2
        early_rate = F(2, 3)*a**3*(1-F(hi, SCALE))
        assert min(live_early, live_late, early_rate, late_rate) >= 0
        early = early_rate*live_early*live_late**2
        late = late_rate*live_late*live_early**2
        yield [round_down(z/grid) for z in (early, early, late, late)]
        lo, hi = lo_next, hi_next


def paired_minimum(records):
    """Sum p_i p_j min(g_i s_j,g_j s_i) on both copies, without a quadratic table."""
    ordered = sorted(records, key=lambda row: F(row[1], row[2]))
    suffix = sum(p*s for p, _, s in ordered)
    total = 0
    for p, g, s in ordered:
        suffix -= p*s
        total += p*g*(p*s+2*suffix)
    return total


class PulseCertificate:
    def __init__(self, deadline, window=4, grid=GRID):
        self.deadline, self.window, self.grid = deadline, window, grid
        self.weights = poisson_weights(grid)
        rates = comparison_rows()
        transpose = [[] for _ in rates]
        for i, row in enumerate(rates):
            for j, w in row:
                transpose[j].append((i, w))
        probability = [0]*len(rates)
        probability[INITIAL] = SCALE
        self.before = []
        for _ in range(window*grid):
            self.before.append([v*self.weights[0]//SCALE for v in probability])
            probability = stochastic_step(probability, transpose, self.weights)
        survival = [SCALE*int(bool(i % 64)) for i in range(len(rates))]
        failure = [SCALE-v for v in survival]
        self.after = {}
        for j in range(deadline*grid+1):
            if j >= (deadline-window)*grid:
                self.after[j] = survival, failure
            if j < deadline*grid:
                survival = stochastic_step(survival, rates, self.weights)
                failure = stochastic_step(failure, rates, self.weights)

    def score(self):
        t = self.deadline*self.grid
        baseline = 1-(1-F(self.after[t][0][INITIAL], SCALE))**2
        extra = [F(0)]*4
        for j, masses in enumerate(donor_rates(self.grid, self.window*self.grid)):
            survival = self.after[t-j][0]
            failure = self.after[t-j-1][1]
            for slot, mass in enumerate(masses):
                occupied, empty = [], []
                for i, p in enumerate(self.before[j]):
                    gain = max(0, survival[i | (1 << slot)]+failure[i]-SCALE)
                    if p and gain and failure[i]:
                        (occupied if i % 64 else empty).append((p, gain, failure[i]))
                value = paired_minimum(occupied+empty)-paired_minimum(empty)
                extra[slot] += F(mass*value, SCALE**5)
        return baseline, extra


if __name__ == "__main__":
    for deadline, window, grid, raw_bounds in (
        (32, 4, 64, (4661088, 26965, 3701, 213181, 193034)),
        (33, 5, 256, (4568483, 31274, 4415, 240101, 217961)),
    ):
        base, gains = PulseCertificate(deadline, window, grid).score()
        assert all(value > F(bound, 10**7) for value, bound in zip([base, *gains], raw_bounds))
        floor = F(99, 100)*(base+sum(gains))
        assert floor > (F(50469, 100000) if deadline == 32 else F(50116, 100000))
        print("Deadline, baseline, four incoming gains and passive-adjusted floor",
              deadline, float(base), [round(float(g), 7) for g in gains], float(floor), flush=True)
