"""Exact draws and relative counts using the physical bias on buffered neutral chains."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from random import SystemRandom

from affine_physical_xor_path import local_interval, weighted_stage_selector
from exact_padded_old_transfer import odds_coin
from passive_packet_perfect_sample import coin, weighted_index
from planar_physical_parity_joins import buffered_repetitions, locality_error
from sparse_middle_matching import PhysicalMiddle, chain_layers
from xor_output_parity_path import ParityStage, from_parity_clauses


SWITCH_COEFFICIENT = F(2, 21325)


def physical_word(lengths, deficits):
    """None denotes root one. Otherwise each deficit counts trailing ones on its chain."""
    root = int(deficits is None)
    if deficits is None:
        deficits = lengths
    if len(deficits) != len(lengths) or any(not 0 <= d <= n for d, n in zip(deficits, lengths)):
        raise ValueError("one bounded deficit is required on each chain")
    bits = [root, 1-root]*max(3, len(lengths))
    for n, d in zip(lengths, deficits):
        bits.extend([0, 1]*(4*(n-d)))
        bits.extend([1, 0]*(4*d))
    return tuple(bits)


class GeometricChains:
    """Use W(d) <= W(0)*h**sum(d), with a separate root-one label of positive mass."""
    def __init__(self, lengths, h):
        self.lengths = tuple(lengths)
        self.h = F(h)
        if not lengths or min(lengths) < 1 or not 0 < self.h < 1:
            raise ValueError("expected nonempty positive lengths and a geometric ratio in (0,1)")
        self.peak = (0,)*len(lengths)
        self.weights = [tuple(self.h**d for d in range(n+1)) for n in self.lengths]
        self.product_mass = prod(sum(row) for row in self.weights)

    def prepare_label_sampler(self, selector):
        """selector(label, coefficient pairs) chooses in proportion to coefficient times true mass."""
        sector = selector(((self.peak, self.product_mass), (None, 1)))

        def draw(rng):
            while True:
                if sector(rng) is None:
                    if rng.randrange(4) == 0:
                        return None
                    continue
                label = tuple(weighted_index(row, rng) for row in self.weights)
                if label == self.peak:
                    if rng.randrange(4) == 0:
                        return label
                    continue
                bound = 4*self.h**sum(label)
                choose = selector(((label, 1), (self.peak, bound)))
                if odds_coin(lambda: choose(rng) == label, rng):
                    return label
        return draw

    def cutoff(self, epsilon):
        """Upper-bound the tail by epsilon times the zero-deficit mass."""
        g = (1+self.h)/2
        limit = sum(self.lengths)
        t = 0
        tail = g/(1-g)**len(self.lengths)
        while t < limit and tail > epsilon:
            t += 1
            tail *= g
        return t

    def labels_through(self, cutoff):
        stack = [((), cutoff)]
        while stack:
            prefix, left = stack.pop()
            if len(prefix) == len(self.lengths):
                yield prefix
            else:
                for d in range(min(self.lengths[len(prefix)], left)+1):
                    stack.append((prefix+(d,), left-d))

    def count_interval(self, epsilon, interval):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        eta = epsilon/4
        cutoff = self.cutoff(eta)
        lo, hi = interval(None, eta)
        for label in self.labels_through(cutoff):
            left, right = interval(label, eta)
            lo += left
            hi += right
        return lo, hi if cutoff == sum(self.lengths) else (1+eta)*hi


def named_indices(path, named_edges):
    body, stage = path.body, path.stage
    index = {frozenset(body.parent_ids[v] for v in stage.scopes[i]): i for i in range(len(stage.edge_groups))}
    order = tuple(index[frozenset(e)] for e in named_edges)
    if len(order) != len(index) or len(set(order)) != len(index):
        raise ValueError("the named word must use each physical path edge once")
    if any(stage.base.groups[g].table != (0, 1, 1, 0) for gs in stage.edge_groups for g in gs):
        raise ValueError("this layout needs the unsigned physical path")
    return order


def marked_order(path, named_edges, marked):
    order = named_indices(path, named_edges)
    if any(i not in range(len(order)) for i in marked):
        raise ValueError("unknown marked parity")
    stage = path.stage
    groups = {g for i in marked for g in stage.edge_groups[order[i]]}
    return buffered_repetitions(stage.base.groups, stage.base.letters, groups)


def physical_stage_selector(weighted_stages):
    """Use independent marked sites when their joint product envelope is at most two."""
    stages = tuple(weighted_stages)
    charts = [(st, b, st.gas(b), a*st.reference(b)) for st, a in stages for b in (0, 1)]
    rates = charts[0][2].rates
    if sum(rates) > F(1, 2) or any(gas.rates != rates for _, _, gas, _ in charts):
        return weighted_stage_selector(stages)
    probabilities = tuple(r/(1+r) for r in rates)
    weights = [w for _, _, _, w in charts]

    def select(rng):
        while True:
            st, b, gas, _ = charts[weighted_index(weights, rng)]
            marked = {v for v, p in enumerate(probabilities) if coin(p, rng)}
            tau, _ = st.base.objects(b, marked)
            if b != int(2*sum(tau) > st.base.n):
                continue
            while marked:
                queue = [marked.pop()]
                for v in queue:
                    found = marked & gas.ports[v]
                    queue.extend(found)
                    marked.difference_update(found)
                if not gas.thin(frozenset(queue), rng):
                    break
            else:
                return st
    return select


def prepare_physical_draw(law, fixed, body):
    def selector(choices):
        records = [(fixed(label), label, coefficient) for label, coefficient in choices]
        select = physical_stage_selector((st, a) for st, _, a in records)
        labels = {st: label for st, label, _ in records}
        return lambda rng: labels[select(rng)]
    draw_label = law.prepare_label_sampler(selector)

    def draw(rng=None):
        rng = SystemRandom() if rng is None else rng
        stage = fixed(draw_label(rng))
        return body.named_draw(*stage.prepare_full_sampler()(rng))
    return draw


class PhysicalChain:
    """A complete path with the marked layout and the eight-port variables of chain_layers."""
    def __init__(self, path, named_edges, lengths, h):
        self.path, self.lengths = path, tuple(lengths)
        self.order = named_indices(path, named_edges)
        self.law = GeometricChains(self.lengths, h)
        self.stage = lru_cache(maxsize=4)(self.fixed)

    def fixed(self, label):
        st = self.path.stage
        word = physical_word(self.lengths, label)
        syndrome = {st.scopes[i]: b for i, b in zip(self.order, word, strict=True)}
        return ParityStage(st.source, syndrome, len(st.edge_groups[0]))

    def prepare_sampler(self):
        return prepare_physical_draw(self.law, self.stage, self.path.body)

    def count_interval(self, epsilon):
        return self.law.count_interval(epsilon, lambda label, eta: local_interval(self.stage(label), eta))


def from_marked_chain_clauses(clauses, spacer, named_edges, lengths, coupling, parent_pins=None):
    """Reorder an original compiler output with its supplied equality multiplicity J.

    Return the permuted row indices, demanded spacer, and exact counter/sampler for the result.
    Short finite prefixes and strengths outside the bias certificate use complete enumeration.
    """
    first = from_parity_clauses(clauses, spacer, 0, {}, parent_pins)
    nroot = 2*max(3, len(lengths))
    layers = chain_layers(lengths, repeats=4)
    if len(named_edges) != 2*len(layers[0]):
        raise ValueError("chain lengths disagree with the number of named parities")
    marked = set(range(nroot+1, len(named_edges), 2))
    permutation, demand = marked_order(first, named_edges, marked)
    path = from_parity_clauses([clauses[j] for j in permutation], spacer, demand, {}, parent_pins)
    base = path.stage.base
    g = path.stage.edge_groups[0][0]
    repeat, = set(Counter(j for _, j in base.positions[g]).values())
    h = None
    if coupling >= 15 and coupling % 5 == 0 and base.penalty <= F(1, 1 << 96):
        theta, zeta, error = locality_error(repeat, coupling, spacer)
        gain = SWITCH_COEFFICIENT*theta
        if zeta <= F(1, 16) and error + F(4, 1 << base.n) <= gain:
            h = 1/(1+gain)
    if h is not None:
        target = PhysicalChain(path, named_edges, lengths, h)
    else:
        order = named_indices(path, named_edges)
        numbered = [[((order[v], order[w]), mask) for (v, w), mask in layer] for layer in layers]
        target = PhysicalMiddle(path, numbered)
    return permutation, demand, target
