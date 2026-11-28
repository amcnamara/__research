"""Rational lower bounds for a native Q site's first extra pulse from its two P parents."""

from collections import Counter
from fractions import Fraction as F
from math import factorial, prod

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


def donor_rates(grid, steps, donors):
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
        states = {"birth": (early_rate, live_early), "live": (late_rate, live_late), "off": (0, 1)}
        events = [states[role] for role in donors]
        yield [round_down(F(rate, grid)*prod(s for j, (_, s) in enumerate(events) if i != j))
               for i, (rate, _) in enumerate(events)]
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


def cross_minimum(left, right):
    if left is right:
        return paired_minimum(left)
    return (paired_minimum(left+right)-paired_minimum(left)-paired_minimum(right))//2


class PulseCertificate:
    def __init__(self, deadline, window=4, grid=GRID):
        self.deadline, self.window, self.grid = deadline, window, grid
        self.weights = poisson_weights(grid)
        rates = comparison_rows()
        self.transpose = [[] for _ in rates]
        for i, row in enumerate(rates):
            for j, w in row:
                self.transpose[j].append((i, w))
        self.forward = {}
        survival = [SCALE*int(bool(i % 64)) for i in range(len(rates))]
        failure = [SCALE-v for v in survival]
        self.after = {}
        for j in range(deadline*grid+1):
            if j >= (deadline-window)*grid:
                self.after[j] = survival, failure
            if j < deadline*grid:
                survival = stochastic_step(survival, rates, self.weights)
                failure = stochastic_step(failure, rates, self.weights)

    def before(self, word):
        if word not in self.forward:
            probability = [0]*len(self.transpose)
            probability[word] = SCALE
            records = []
            for _ in range(self.window*self.grid):
                records.append([v*self.weights[0]//SCALE for v in probability])
                probability = stochastic_step(probability, self.transpose, self.weights)
            self.forward[word] = records
        return self.forward[word]

    def score(self, cores=(INITIAL, INITIAL), donors=("birth", "birth", "live", "live")):
        t = self.deadline*self.grid
        baseline = 1-prod(1-F(self.after[t][0][word], SCALE) for word in cores)
        extra = [F(0)]*4
        forward = {word: self.before(word) for word in set(cores)}
        for j, masses in enumerate(donor_rates(self.grid, self.window*self.grid, donors)):
            survival = self.after[t-j][0]
            failure = self.after[t-j-1][1]
            for slot, mass in enumerate(masses):
                if not mass:
                    continue
                all_records, empty_records = {}, {}
                for word, history in forward.items():
                    all_records[word], empty_records[word] = [], []
                    for i, p in enumerate(history[j]):
                        gain = max(0, survival[i | (1 << slot)]+failure[i]-SCALE)
                        if p and gain and failure[i]:
                            record = p, gain, failure[i]
                            all_records[word].append(record)
                            if not i % 64:
                                empty_records[word].append(record)
                a, b = cores
                value = cross_minimum(all_records[a], all_records[b])-cross_minimum(empty_records[a], empty_records[b])
                extra[slot] += F(mass*value, SCALE**5)
        return baseline, extra


def snapshot_profiles(model, bits, k):
    """Read both lower Q words and four admissible donor tests from the actual native clones."""
    position = {v: (p, j) for p, fiber in model.fibers.items() for j, v in enumerate(fiber)}
    donors = {v: ["off"]*4 for v in range(k, 2*k)}
    for tail, head, _ in model.effective[8*k:12*k]:
        p, outlet = position[-tail]
        q, slot = position[head]
        role = "off"
        if bits[-tail-1]:
            role = "live"
        elif outlet == 1 and bits[model.fibers[p][0]-1]:
            role = "birth"
        donors[(q-1)//2][slot] = role
    profiles = Counter()
    for v, source in donors.items():
        words = tuple(sorted(sum(bits[x-1] << j for j, x in enumerate(model.fibers[p]))
                             for p in (2*v+1, 2*v+2)))
        profiles[words, tuple(source)] += 1
    return profiles


def renewal_floor(certificate, profiles):
    total = F(0)
    for (words, donors), count in profiles.items():
        base, gains = certificate.score(words, donors)
        total += count*(base+sum(gains))
    return total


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
