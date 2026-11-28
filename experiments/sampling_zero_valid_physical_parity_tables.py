"""Exact physical sampling on a repeated XOR path under sparse tables accepting the default."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod
from random import SystemRandom

from affine_physical_xor_path import AffineParityPath, local_interval
from known_parent_xor_gas import BITS, WeightedGas, chart_factors, chart_selector
from xor_output_parity_path import from_parity_clauses


def table_index(scope, word):
    # The first named site is the most significant bit, as in the two-layer scorer.
    value = 0
    for site in scope:
        value = 2*value + ((word >> site) & 1)
    return value


def checked_tables(width, tables):
    result = []
    for scope, allowed in tables:
        scope = tuple(scope)
        if (not scope or len(set(scope)) != len(scope) or any(e not in range(width) for e in scope)
                or not isinstance(allowed, int) or allowed < 0 or allowed.bit_length() > 1 << len(scope)):
            raise ValueError("invalid parity scope or allowed table")
        result.append((scope, allowed))
    return tuple(result)


def marked_cycle_mass(fields, cycle, pins=None):
    """Transfer with two arbitrary unnormalized marked parity weights per edge."""
    pins = {} if pins is None else pins
    if len(cycle) < 2 or set(cycle) != set(range(len(fields))) or len(cycle) != len(fields):
        raise ValueError("the cycle must permute the physical edges")
    if any(i not in cycle or bit not in BITS for i, bit in pins.items()):
        raise ValueError("invalid interval pin")
    total = 0
    first = cycle[0]
    for bit in BITS:
        if pins.get(first, bit) != bit:
            continue
        even, odd = (fields[first][0], 0) if bit == 0 else (0, fields[first][1])
        for site in cycle[1:]:
            zero, one = fields[site]
            even, odd = ((even+odd)*zero if pins.get(site) != 1 else 0,
                         even*one if pins.get(site) != 0 else 0)
        total += even if bit else even+odd
    return total


class ObservedParityPath:
    """Each table is (zero-based edge scope, bit mask of allowed tuples)."""

    def __init__(self, local, tables, odd_multiplier=1, *, reference_word=None):
        st = local.stage
        pins = {i: b for i, b in enumerate(st.targets[:len(st.edge_groups)]) if b is not None}
        self._prepare_host(local, tables, st.zones[:len(st.edge_groups)], pins, reference_word, odd_multiplier)
        self.work_groups = st.edge_groups
        supports = AffineParityPath(local, [])
        self.fixed = lru_cache(maxsize=8)(lambda word: supports.stage_at(self.full_mask, word))
        self.signs = [sum(st.base.groups[g].table[0] for g in gs) % 2 for gs in st.edge_groups]

    def _prepare_host(self, local, tables, zones, pins, reference_word, odd_multiplier=1):
        self.local = local
        st = local.stage
        self.width = len(zones)
        self.full_mask = (1 << self.width)-1
        self.odd_multiplier = F(odd_multiplier)
        if not 0 < self.odd_multiplier <= 1:
            raise ValueError("the unary odd-site multiplier must be positive and at most one")
        self.tables = checked_tables(self.width, tables)
        self.pins = pins
        pin_mask = sum(1 << i for i in self.pins)
        pin_values = sum(b << i for i, b in self.pins.items())
        self.baseline = pin_values if reference_word is None else reference_word
        if not 0 <= self.baseline <= self.full_mask or self.baseline & pin_mask != pin_values:
            raise ValueError("the reference syndrome must respect the path pins")
        self.removable = self.baseline & ~pin_mask
        self.damped_sites = self.removable
        self.impossible = False
        for scope, allowed in self.tables:
            fixed_mask = table_index(scope, pin_mask)
            fixed_bits = table_index(scope, pin_values)
            if not any((allowed >> z) & 1 and z & fixed_mask == fixed_bits for z in range(1 << len(scope))):
                self.impossible = True
                break
        if not self.impossible and not self.accepts(self.baseline):
            raise ValueError("the reference syndrome must satisfy the observation tables")

        self.physical_count = len(st.base.ports)
        # One selector admits no changes under the individual component cap.
        self.selector_rate = min(st.base.penalty, F(1, 2**96)) if st.base.n == 1 else st.base.penalty
        self.free = tuple(i for i in range(self.width) if i not in self.pins)
        self.vertex = {edge: self.physical_count+j for j, edge in enumerate(self.free)}
        self.ports = [set(st.port(v)) for v in range(self.physical_count)] + [set() for _ in self.free]
        for edge, vertex in self.vertex.items():
            for v in zones[edge]:
                self.ports[vertex].add(v)
                self.ports[v].add(vertex)
        for scope, _ in self.tables:
            sites = {self.vertex[e] for e in scope if e in self.vertex}
            for v in sites:
                self.ports[v].update(sites-{v})
        self.ports = tuple(map(frozenset, self.ports))

    def accepts(self, word):
        return (not self.impossible and 0 <= word <= self.full_mask
                and all(((word >> i) & 1) == b for i, b in self.pins.items())
                and all((allowed >> table_index(scope, word)) & 1 for scope, allowed in self.tables))

    def odd_odds(self, phase):
        st = self.local.stage
        lam = st.base.penalty
        p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
        bias = (1-2*p)**len(st.edge_groups[0])
        ratio = (1-bias)/(1+bias)
        return [self.odd_multiplier*(1/ratio if phase and self.signs[i] else ratio) for i in self.free]

    def odds(self, phase, omission_weight=1):
        if not 0 < omission_weight <= 1:
            raise ValueError("the omission weight must be in (0,1]")
        result = []
        for e, r in zip(self.free, self.odd_odds(phase)):
            bit = 1 << e
            ratio = 1/r if self.baseline & bit else r
            result.append(ratio*omission_weight if self.damped_sites & bit else ratio)
        return result

    def unary_weight(self, word, omission_weight=1):
        changes = ((word ^ self.baseline) & self.damped_sites).bit_count()
        return self.odd_multiplier**word.bit_count()*omission_weight**changes

    def word_from_work(self, work):
        return sum((sum(work[g][0] for g in gs) % 2) << i for i, gs in enumerate(self.work_groups))

    def split(self, component):
        marks = frozenset(v for v in component if v < self.physical_count)
        extra = [v-self.physical_count for v in component if v >= self.physical_count]
        word = self.baseline ^ sum(1 << self.free[i] for i in extra)
        return word, marks, extra

    def gas(self, phase, omission_weight=1):
        st = self.local.stage
        ratios = self.odds(phase, omission_weight)
        rates = [self.selector_rate]*st.base.n + [st.theta]*len(st.base.letters) + ratios

        def activity(component):
            word, marks, extra = self.split(component)
            if not self.accepts(word):
                return F(0)
            price = prod(ratios[i] for i in extra)
            return price*self.fixed(word).activity(phase, marks) if marks else price

        def thin(component, rng):
            word, marks, _ = self.split(component)
            return self.accepts(word) and (not marks or self.fixed(word).trial(phase, marks, rng) is not None)

        return WeightedGas(self.ports, rates, activity, thin)

    def reference(self, phase):
        return self.fixed(self.baseline).reference(phase)*self.odd_multiplier**self.baseline.bit_count()

    def prepare_word_sampler(self, omission_weight=1):
        if self.impossible:
            raise ValueError("the pins exclude every entry of an observation table")
        st = self.local.stage
        gases = [self.gas(b, omission_weight) for b in BITS]
        choose = chart_selector(gases, [self.reference(b) for b in BITS])

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                phase = choose(rng)
                support = frozenset().union(*gases[phase].sample(gases[phase].host, rng))
                word, marks, _ = self.split(support)
                tau, _ = st.base.objects(phase, marks)
                if phase == int(2*sum(tau) > st.base.n):
                    return word
        return draw

    def prepare_sampler(self):
        draw_word = self.prepare_word_sampler()

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            word = draw_word(rng)
            return self.local.body.named_draw(*self.fixed(word).prepare_full_sampler()(rng))
        return draw

    def count_interval(self, epsilon, omission_weight=1):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        if self.impossible:
            return F(0), F(0)
        st = self.local.stage
        if st.base.n > 1 and epsilon < F(4, 1 << st.base.n):
            value = sum(self.unary_weight(w, omission_weight)*self.fixed(w).exact_count()
                        for w in range(1 << self.width) if self.accepts(w))
            return value, value
        lower = upper = 0
        for phase in BITS:
            gas = self.gas(phase, omission_weight)
            lo = hi = self.reference(phase)
            for _, _, left, right in chart_factors(gas, epsilon/(8*len(gas.host))):
                lo *= left
                hi *= right
            lower += lo
            upper += hi
        retained = F(1) if st.base.n == 1 else 1-F(1, 1 << st.base.n)
        return st.scale*retained*lower, st.scale*upper

    def observation_probability(self, epsilon):
        lo, hi = self.count_interval(F(epsilon)/4)
        base_lo, base_hi = local_interval(self.local.stage, F(epsilon)/4)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def atom_probability(self, parents, completion, epsilon):
        st = self.local.stage
        word = self.word_from_work(completion[1])
        if not self.accepts(word):
            return F(0), F(0)
        mass = st.atom_weight(parents, completion)*self.odd_multiplier**word.bit_count()
        lo, hi = self.count_interval(epsilon)
        return F(mass, hi), min(F(1), F(mass, lo))


def from_exclusion_cycle(clauses, spacer, demand_after, cycle, parent_pins=None, parity_pins=None,
                         demand_step=None):
    """The cycle lists actual printed parent-ID pairs in the order of the two matchings."""
    local = from_parity_clauses(clauses, spacer, demand_after, parity_pins or {}, parent_pins, demand_step)
    st, body = local.stage, local.body
    edge_index = {frozenset(body.parent_ids[j] for j in st.scopes[i]): i
                  for i in range(len(st.edge_groups))}
    cycle = tuple(edge_index[frozenset(edge)] for edge in cycle)
    if len(cycle) < 2 or len(cycle) % 2 or len(cycle) != len(edge_index) or len(set(cycle)) != len(cycle):
        raise ValueError("the two matchings must alternate around an even permutation of the path edges")
    observations = [((v, cycle[(i+1) % len(cycle)]), 7) for i, v in enumerate(cycle)]
    return ObservedParityPath(local, observations)
