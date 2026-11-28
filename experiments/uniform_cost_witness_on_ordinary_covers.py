"""Compile logarithmic-depth routing with one cost angle on the entire literal printer."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F

from native_witness_circuit_on_ordinary_covers import NativeWitnessCircuit


def pinned_polynomial(rows, decorated):
    """Integer coefficients of four times the native loss, a=r=y=pad=0."""
    n = max(abs(v) for row in rows for v in row)
    stride, width = 3+int(decorated), 10+3*int(decorated)
    terms = Counter()
    for f, row in enumerate(rows):
        previous = ()
        for i, literal in enumerate(row):
            x, eps = abs(literal), 1 if literal > 0 else -1
            v = n+2+f*width+i*stride
            p = (*previous, v)
            terms[()] += 4
            terms[x,] += 2*eps
            terms[p] -= 3
            terms[(x, *p)] -= eps
            terms[v+2,] += 1
            terms[x, v+2] += eps
            if decorated:
                for key in ((), previous, (v,), p):
                    terms[key] += 1
            previous = (v,)
        terms[()] += 2
        terms[previous] += 2
    return {scope: coefficient for scope, coefficient in terms.items() if coefficient}


def xor_labels(scope, labels):
    value = 0
    for v in scope:
        value ^= labels[v]
    return value


@dataclass
class PulseWindow:
    period: int
    labels: dict
    negative: tuple
    angle: F


def pulse_window(terms, selected, turns):
    """Isolate disjoint pairs or triples of common coefficient magnitude."""
    selected = set(selected)
    magnitudes = {abs(terms[s]) for s in selected}
    if len(magnitudes) != 1:
        raise ValueError("a window requires one nonzero magnitude")
    abstract = {}
    next_id = 0
    for scope in sorted(selected):
        if len(scope) not in (2, 3) or any(v in abstract for v in scope):
            raise ValueError("the selected supports must be disjoint pairs or triples")
        ids = tuple(range(next_id, next_id+len(scope)-1))
        for v, k in zip(scope[:-1], ids):
            abstract[v] = (k,)
        abstract[scope[-1]] = ids
        next_id += len(ids)
    for scope in terms:
        for v in scope:
            if v not in abstract:
                abstract[v] = (next_id,)
                next_id += 1
    constraints = defaultdict(set)
    for scope in terms:
        form = set()
        for v in scope:
            form.symmetric_difference_update(abstract[v])
        if form:
            last = max(form)
            constraints[last].add(tuple(sorted(form-{last})))
        else:
            assert not scope or scope in selected
    bound = max(map(len, constraints.values()), default=0)
    period = 1 << bound.bit_length()
    codes = []
    for k in range(next_id):
        blocked = {xor_labels(co, codes) for co in constraints[k]}
        codes.append(next(val for val in range(period) if val not in blocked))
    labels = {v: xor_labels(co, codes) for v, co in abstract.items()}
    assert {s for s in terms if s and xor_labels(s, labels) == 0} == selected
    negative = tuple(s[0] for s in sorted(selected) if terms[s] < 0)
    return PulseWindow(period, labels, negative, F(4)*turns/(period*magnitudes.pop()))


@dataclass(frozen=True)
class Route:
    control: int
    target: int
    offset: int
    port: int = 0
    previous: int = 0

    def support(self):
        return tuple(sorted(v for v in (self.control, self.target, self.previous) if v))


class UniformCostCircuit(NativeWitnessCircuit):
    def __init__(self, base, rows, walks, decorated):
        super().__init__(base, rows, walks, decorated, store_in_helper=True)
        self.base = base
        self.n = (self.anchor-1)//2
        self.terms = pinned_polynomial(base, decorated)

    def base_name(self, name):
        if name < self.anchor:
            return (name+1)//2
        f, slot = divmod(name-self.anchor-1, self.width)
        return self.n+2+(f//2)*self.width+slot

    def lift_sites(self, base_sites):
        sites = set()
        for v in base_sites:
            if v <= self.n:
                sites.update((2*v-1, 2*v))
            else:
                f, slot = divmod(v-self.n-2, self.width)
                sites.update(self.anchor+1+(2*f+j)*self.width+slot for j in (0, 1))
        return sites

    def initial_uniform_pins(self):
        root = abs(self.base[0][0])
        root_first = sum(abs(row[0]) == root for row in self.base)
        root_negative = sum(row[0] == -root for row in self.base)
        other_negative = sum(row[0] < 0 and row[0] != -root for row in self.base)
        pins = set()
        for f, row in enumerate(self.rows):
            t = self.base[f//2][0] == -root
            for i in range(3):
                v = self.vertex(f, i)
                pins.update((v+1, v+2))
                if t:
                    pins.add(v)
                if self.decorated and not t:
                    pins.add(v+3)
        return pins, root_first, root_negative, 2*(root_negative-other_negative)

    def routing_batches(self):
        for batch in self.copy_batches():
            routes = []
            for g in batch:
                f, pos = g.address
                if f % 2:
                    continue
                i, local = divmod(pos, self.row_stride)
                indirect = local == 0 and i > 0
                link = Route(self.base_name(g.control), self.base_name(g.target), g.offset,
                             self.base_name(self.vertex(f, i)) if indirect else 0,
                             self.base_name(self.vertex(f, i-1)) if indirect else 0)
                routes.append(link)
            if routes:
                yield routes

    def batches(self):
        for routes in self.routing_batches():
            packed = []
            occupied = defaultdict(set)
            for link in routes:
                support = link.support()
                forbidden = set().union(*(occupied[v] for v in support))
                color = next(c for c in range(len(packed)+1) if c not in forbidden)
                if color == len(packed):
                    packed.append([])
                packed[color].append(link)
                for v in support:
                    occupied[v].add(color)
            yield from packed

    def steps(self):
        """A window is a list of base Pauli supports and an angle in units of pi."""
        for batch in self.batches():
            targets = [g.target for g in batch]
            endpoints = [v for g in batch for v in (g.control, g.target)]
            yield 'H', targets
            if batch[0].previous:
                ports = [g.port for g in batch]
                path_pairs = [tuple(sorted((g.port, g.previous))) for g in batch]
                triples = [g.support() for g in batch]
                yield 'exp_iX', (F(1, 4), ports)
                yield 'window', (-F(1, 4), path_pairs)
                yield 'H', ports
                yield 'window', (-F(1, 4), triples)
                yield 'H', ports
                yield 'window', (F(1, 4), path_pairs)
                yield 'exp_iX', (-F(1, 4), ports)
            else:
                yield 'window', (F(1, 4), [g.support() for g in batch])
            yield 'exp_iZ', (-F(1, 4), endpoints)
            yield 'H', targets
            yield 'X', [g.target for g in batch if g.offset]

    def window_instructions(self, turns, supports):
        p = pulse_window(self.terms, supports, turns)
        sign_flip = self.lift_sites(p.negative)
        yield 'X', sign_flip
        for value in range(p.period):
            flip = self.lift_sites(v for v, label in p.labels.items()
                                   if (value & label).bit_count() % 2)
            yield 'X', flip
            yield 'all_phase', p.angle
            yield 'X', flip
        yield 'X', sign_flip

    def instructions(self):
        """Every all_phase step applies its angle to every single printed row."""
        pins, mult, root_field, anchor_field = self.initial_uniform_pins()
        yield 'X', pins
        yield 'H', self.roots | {self.anchor}
        for echo in range(2):
            yield 'all_phase', F(1, mult)
            yield 'phase_on_one', (F(-root_field, mult), self.roots)
            yield 'phase_on_one', (F(-anchor_field, mult), {self.anchor})
            if echo == 0:
                yield 'exp_iX', (F(1, 4), {self.anchor})
        yield 'exp_iX', (-F(1, 8), self.roots)
        yield 'H', {self.anchor}
        yield 'X', pins
        for op, args in self.steps():
            if op == 'window':
                turns, supports = args
                yield from self.window_instructions(turns, supports)
            elif op.startswith('exp_'):
                turns, sites = args
                by_count = defaultdict(list)
                for site, count in Counter(sites).items():
                    by_count[count].append(site)
                for count, group in by_count.items():
                    yield op, (count * turns, self.lift_sites(group))
            else:
                yield op, self.lift_sites(args)
        yield 'X', self.final_pins()
