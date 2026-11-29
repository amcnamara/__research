"""Exact marked jump probabilities and conditional paths for uniform strict parity repair."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import ceil, factorial, lcm, log
from random import SystemRandom


def movable_components(repair, word):
    """Close the initially legal sites under possible newly failed rows, then split by scope."""
    failed = repair.syndrome(word)
    hits = repair.incidences
    wrong = [(rows & failed).bit_count() for rows in hits]
    degrees = [rows.bit_count() for rows in hits]
    active = {i for i, count in enumerate(wrong) if 2*count > degrees[i]}
    touched = 0
    for i in active:
        touched |= hits[i]
    while True:
        possible = touched & ~failed
        added = [i for i, rows in enumerate(hits) if i not in active
                 and 2*(wrong[i] + (rows & possible).bit_count()) > degrees[i]]
        if not added:
            break
        active.update(added)
        for i in added:
            touched |= hits[i]
    remaining = set(active)
    components = []
    while remaining:
        root = min(remaining)
        remaining.remove(root)
        component = [root]
        for i in component:
            adjacent = sorted(j for j in remaining if hits[i] & hits[j])
            remaining.difference_update(adjacent)
            component.extend(adjacent)
        components.append(tuple(sorted(component)))
    return tuple(components)


def enter_clock(rate, degree, target):
    """Convolve t^degree exp(-rate*t) with the target state's exponential holding factor."""
    if target == rate:
        return {(rate, degree+1): Fraction(1,degree+1)}
    delta = target-rate
    terms = {(rate, k): Fraction((-1)**(degree-k)*factorial(degree),
                                 factorial(k)*delta**(degree-k+1))
             for k in range(degree+1)}
    terms[target,0] = -terms[rate,0]
    return terms


def nonzero(table):
    return {key: value for key, value in table.items() if value}


def rational_choice(options, weights, rng):
    denominator = lcm(*(w.denominator for w in weights))
    integers = [int(w*denominator) for w in weights]
    total = sum(integers)
    if total == 0:
        raise ValueError("the requested marked event has probability zero")
    draw = rng.randrange(total)
    for option, weight in zip(options, integers):
        if draw < weight:
            return option
        draw -= weight
    raise ArithmeticError("the rational choice did not exhaust its weights")


class ComponentPassage:
    """The cutoff tests the original signed losses of every supplied kernel translate."""

    def __init__(self, repair, start, *, width=None):
        self.repair = repair
        self.start = start
        self.components = movable_components(repair, start)
        if width is not None and any(len(c)>width for c in self.components):
            raise ValueError("a movable component exceeds the supplied width")
        self.active = sum(1 << i for comp in self.components for i in comp)
        self.limit = (3*len(repair.rows)-1)//32
        full = (1 << len(repair.rows))-1
        self.rows = []
        for component in self.components:
            rows = 0
            for i in component:
                rows |= repair.incidences[i]
            self.rows.append(rows)
            full &= ~rows
        self.constant = self._score(start, full)
        self.masses = lru_cache(maxsize=64)(self._masses)

    def _score(self, word, rows):
        scores = []
        for g in self.repair.shifts:
            candidate = word ^ g
            missing = rows
            for i, literals in enumerate(self.repair.satisfied):
                missing &= ~literals[candidate >> i & 1]
            scores.append(min(missing.bit_count(), self.limit+1))
        return tuple(scores)

    def _next(self, word, sites):
        failed = self.repair.syndrome(word)
        return [word ^ (1 << i) for i in sites
                if 2*(failed & self.repair.incidences[i]).bit_count()
                > self.repair.incidences[i].bit_count()]

    def _clock(self, word, component, rows):
        # Integer states below record only changes inside this component.
        todo = [word]
        seen = {word}
        edges = {}
        for state in todo:
            edges[state] = self._next(state, component)
            for target in edges[state]:
                if target not in seen:
                    seen.add(target)
                    todo.append(target)
        scores = {state: self._score(state, rows) for state in todo}
        order = sorted(todo, key=lambda state: (self.repair.syndrome(state)&rows).bit_count(),
                       reverse=True)
        probabilities = defaultdict(Counter)
        probabilities[word][0,len(edges[word]),0] = Fraction(1)
        occupancy = Counter()
        jump = Counter()
        for state in order:
            for (h, rate, power), value in nonzero(probabilities[state]).items():
                occupancy[h,scores[state],rate,power] += value
                for target in edges[state]:
                    jump[h+1,scores[target],rate,power] += value
                    for (j, d), factor in enter_clock(rate, power, len(edges[target])).items():
                        probabilities[target][h+1,j,d] += value*factor
        return nonzero(occupancy), nonzero(jump)

    def _product(self, left, right):
        out = Counter()
        for (h, a, j, d), v in left.items():
            for (k, b, l, e), w in right.items():
                score = tuple(min(x+y, self.limit+1) for x,y in zip(a,b))
                out[h+k,score,j+l,d+e] += v*w
        return nonzero(out)

    def _masses(self, word):
        # P[j] is the probability the j-th jump exists and lands on a passing word.
        if (word ^ self.start) & ~self.active:
            raise ValueError("a descendant must agree on the frozen sites")
        occupancy = {(0,self.constant,0,0): Fraction(1)}
        flux = {}
        for component, rows in zip(self.components, self.rows):
            local, local_flux = self._clock(word, component, rows)
            new_flux = Counter(self._product(flux, local))
            new_flux.update(self._product(occupancy, local_flux))
            flux = nonzero(new_flux)
            occupancy = self._product(occupancy, local)
        masses = Counter()
        masses[0] = Fraction(any(32*self.repair.ordinary_loss(word^g)<3*len(self.repair.rows)
                                 for g in self.repair.shifts))
        for (h, score, rate, power), value in flux.items():
            if min(score) <= self.limit:
                assert rate >= 1
                masses[h] += value * Fraction(factorial(power), rate**(power+1))
        assert all(0 <= p <= 1 for p in masses.values())
        return nonzero(masses)

    def marked_path(self, rng=None):
        """Sample a full honest jump path weighted by its number of passing visits."""
        rng = SystemRandom() if rng is None else rng
        masses = self.masses(self.start)
        j = rational_choice(tuple(masses), tuple(masses.values()), rng)
        state = self.start
        path = [state]
        sites = tuple(i for comp in self.components for i in comp)
        for remaining in range(j-1,-1,-1):
            choices = self._next(state, sites)
            weights = [self.masses(y).get(remaining,Fraction(0)) for y in choices]
            state = rational_choice(choices, weights, rng)
            path.append(state)
        while choices := self._next(state, sites):
            state = rng.choice(choices)
            path.append(state)
        return tuple(path)

    def multiplicity(self, path):
        return sum(any(32*self.repair.ordinary_loss(w^g)<3*len(self.repair.rows)
                       for g in self.repair.shifts) for w in path)

    def passing_path(self, rng=None):
        """Sample the exact original jump chain conditional on any passing visit."""
        rng = SystemRandom() if rng is None else rng
        if not self.masses(self.start):
            return None
        while True:
            path = self.marked_path(rng)
            if rng.randrange(self.multiplicity(path)) == 0:
                return path

    def estimate(self, relative_error, failure_probability, rng=None):
        """Return a relative estimate of infinite-horizon passage, including exact zero."""
        if not 0 < relative_error < 1 or not 0 < failure_probability < 1:
            raise ValueError("the relative error and failure probability must lie in (0,1)")
        rng = SystemRandom() if rng is None else rng
        masses = self.masses(self.start)
        if not masses:
            return Fraction(0)
        weight = sum(masses.values())
        if len(masses) == 1:
            return weight
        trials = ceil(3*len(masses)*log(2/failure_probability)/relative_error**2)
        accepted = 0
        for _ in range(trials):
            path = self.marked_path(rng)
            accepted += rng.randrange(self.multiplicity(path)) == 0
        return weight*accepted/trials
