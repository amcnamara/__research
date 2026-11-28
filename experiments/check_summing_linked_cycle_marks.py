"""Check the local score factors, eliminated probabilities and exact physical correction."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from types import SimpleNamespace

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from dispersed_incidence_blocks import subwords
from known_parent_xor_gas import WeightedGas
from passive_packet_perfect_sample import coin
from sampling_bounded_opposition_cycles import OppositionCycles
from summing_linked_cycle_marks import BinaryFactorLaw, LinkedCycleLaw, cap_acceptor, cooling_depth, rational_factor
from xor_output_parity_path import ParityPath, ParityStage


def factor_checks(rng):
    counts = 0
    for n in range(7):
        variables = tuple(range(n))
        for run in range(9):
            masks = [0]+[rng.randrange(1 << n) for _ in range(2*n)]
            tables = [(m, {f: F(rng.randrange(1, 40), rng.randrange(1, 25)) for f in subwords(m)}) for m in masks]
            order = rng.sample(variables, n) if run % 2 else None
            law = BinaryFactorLaw(variables, tables, order)
            mass = [prod(t[f & m] for m, t in tables) for f in range(1 << n)]
            assert law.total == sum(mass)
            for f, w in enumerate(mass):
                conditional = prod(t[f & m] if f & v else 1-t[f & m] for v, m, t in reversed(law.trace))
                assert law.weight(f) == w and conditional == w/law.total
                counts += 1
            assert law.weight(law.sample(rng)) > 0
            for j in variables:
                assert law.pinned_total(j, 1) == sum(w for f, w in enumerate(mass) if (f >> j) & 1)
    # The shared last bit sees every foreground variable. Its position in the order matters.
    n = 12
    hub = 1 << n
    tables = [(m, {f: 1+f.bit_count() for f in subwords(m)}) for m in (hub | (1 << i) for i in range(n))]
    leaf = BinaryFactorLaw(range(n+1), tables, range(n+1))
    center = BinaryFactorLaw(range(n+1), tables, [n, *range(n)])
    assert leaf.total == center.total and (leaf.peak, center.peak) == (2, n+1)
    return counts, (leaf.peak, center.peak)


def numerical_controls():
    checks = 0
    with localcontext() as ctx:
        ctx.prec = 110
        for b, n in product((4, 8, 16, 48, 160), range(-24, 25)):
            x = F(n, 48)
            q = rational_factor(x, b)
            exact = (Decimal(n)/48).exp()
            assert abs(Decimal(q.numerator)/q.denominator-exact) < Decimal(2)**(1-b)
            checks += 1
    for zeta, volume in product((F(1, 64), F(1, 1009), F(1, 1 << 400)), (1, 10, 1024, 2**128, 2**9000)):
        total = volume*zeta
        d = cooling_depth(total, zeta)
        assert 8*total*(16*zeta)**d <= F(1, 16)
        assert d == 0 or 8*total*(16*zeta)**(d-1) > F(1, 16)
        checks += 1
    return checks


def cap_coins(rng):
    # Exact partition of independent singleton marks. Two selectors exercise the tie at phase zero.
    class Independent(WeightedGas):
        def bounds(self, graph, v, width):
            z = 1+self.activity(frozenset({v}))
            return z, z
        def sample(self, graph, source):
            # A selector can affect the majority; the other sites still affect the vacancy race.
            return {frozenset({v}) for v in graph if coin(marginals[v], source)}
    stage = SimpleNamespace(base=SimpleNamespace(objects=lambda b, c: ([b ^ (i in c) for i in range(2)], ())))
    counts = []
    for size, rate in ((5, F(1, 128)), (5, F(1, 8))):
        rates = (rate,)*size
        weights = [min(rate, F(1, 128))/(v+1) for v in range(size)]
        marginals = [w/(1+w) for w in weights]
        gas = Independent([frozenset()]*size, rates, lambda c: prod(weights[v] for v in c),
                          lambda c, r: coin(prod(weights[v]/rate for v in c), r))
        cap = prod(1+w for w in weights)
        for phase in (0, 1):
            envelope = 8*cap
            mass = F(0)
            for bits in product((0, 1), repeat=size):
                c = frozenset(i for i, b in enumerate(bits) if b)
                tau, _ = stage.base.objects(phase, c)
                if phase == int(2*sum(tau) > len(tau)):
                    weight = prod(weights[i] for i in c)
                    mass += weight
                    proposed = prod(1+r for r in rates)/envelope
                    proposed *= prod(rates[i]**int(i in c)/(1+rates[i]) for i in range(size))
                    proposed *= prod(weights[i]/rates[i] for i in c)
                    assert proposed == weight/envelope
            accept = cap_acceptor(stage, phase, gas, envelope)
            draws = 1200 if size*rate <= F(1, 2) else 40
            hits = sum(accept(rng) for _ in range(draws))
            assert abs(F(hits, draws)-mass/envelope) < (F(1, 22) if draws == 1200 else F(1, 4))
            counts.append(hits)
    return counts


def physical(rng):
    body, rows = physical_fixture()
    weights = literal_masses(body, rows)
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    first, joined = ((0, 1), (2, 3)), ((0, 3), (1, 2))
    cases = ((first, {}, 1), (joined, {}, 0), (first, {0: 1}, 0), (first, {0: 1, 2: 0}, 0))
    comparisons = samples = terms = 0
    for other, pins, minimum in cases:
        path = OppositionCycles(raw, first, other, cutoff=0)
        free = (j for j in range(len(path.generators)) if j not in path.cycle_pins(pins))
        law = LinkedCycleLaw(path, parity_pins=pins, min_depth=minimum, order=free if minimum else None)
        assert law.depth == minimum
        terms += law.term_count
        eligible = {path.raw_word(f): f for f in range(1 << len(path.generators))
                    if all(((path.raw_word(f) >> i) & 1) == z for i, z in pins.items())}
        native_total = sum(weights[w] for w in eligible)
        for w, f in eligible.items():
            surrogate = raw.stage.scale*sum(r*c.weight(f) for r, c in zip(path.references, law.charts))
            assert F(9, 10)*surrogate < weights[w] < F(10, 9)*surrogate
            comparisons += 1
        assert F(9, 10)*raw.stage.scale*law.surrogate_mass < native_total < F(10, 9)*raw.stage.scale*law.surrogate_mass
        for site in range(4):
            actual = F(sum(weights[w] for w in eligible if w >> site & 1), native_total)
            assert abs(actual-law.parity_probability(site)) < F(1, 8)
        if minimum:
            assert law.scopes == {0, 1, 2, 3} and law.term_count == len(law.ports)
            assert all(c.peak == 2 for c in law.charts)
        for _ in range(2):
            bits, colors = law.draw(rng)
            parents = tuple(bits[i] for i in body.parent_ids)
            tau = tuple(bits[i] for i in body.selector_ids)
            work = tuple(tuple(bits[i] for i in ids) for ids in body.work_ids)
            w = sum((work[2*i][0] ^ work[2*i+1][0]) << i for i in range(4))
            assert w in eligible and path.fixed(w).atom_weight(parents, (tau, work, colors)) == literal_weight(
                rows, raw.stage.base, bits, colors)
            samples += 1
        if not minimum and not pins:
            estimate = law.estimate_mass(F(1, 2), F(1, 4), rng)
            assert F(native_total, 2) < estimate < F(3, 2)*native_total
    return comparisons, terms, samples


if __name__ == "__main__":
    print("rational backtrace atoms and opposite star widths", factor_checks(Random(91923)), flush=True)
    print("dyadic exponentials and depth certificates", numerical_controls(), flush=True)
    print("accepted coins in direct and ratio corrections, both tie rules", cap_coins(Random(29290)), flush=True)
    print("literal mass comparisons, physical local terms and full atoms", physical(Random(54721)), flush=True)
