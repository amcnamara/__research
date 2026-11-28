"""Literal signed SAT tables and complete physical draws in a dispersed passive chart."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_padded_xor_physical_completion import fixture
from check_passive_packet_sample import components
from check_physical_gate_graph import holds
from check_physical_xor_parent_law import native_term
from dispersed_passive_sat import DispersedPassive, raw_identifiers
from interior_selector_marginal import W, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS


def native_marked(model, support):
    ring, body = model.ring, model.body
    tau, raw, opened, _, _ = model.local(support)
    fixed = dict(zip(body.selector_ids, tau)) | dict(zip(body.parent_ids, raw))
    free = sorted(set(model.names)-fixed.keys())
    total = 0
    for word in product(BITS, repeat=len(free)):
        bits = fixed | dict(zip(free, word))
        mats = [native_term(holds(r, bits), len(r) == 1, int(j == ring.demand_after), ring.spacer,
                            "open" if j in opened else "closed") for j, r in enumerate(model.rows)]
        total += trace_chain(mats)
    return total


def work_coefficients(model, support):
    """Keep one Boolean atom throughout the mark expansion and the literal trace."""
    tau, raw, opened, _, lefts = model.local(support)
    ring, stage = model.ring, model.stage
    groups = [model.group_at(g, raw) for g in range(len(ring.groups))]
    all_tables = []
    for cs in product(COLORS, repeat=len(lefts)):
        colors = dict(zip(lefts, cs))
        all_tables.append([stage.word_table(g, group, tau, colors, opened) for g, group in enumerate(groups)])
    factor = stage.theta**len(opened)*(W**(ring.spacer+1)-1)**len(model.rows)
    count = 0
    for ix in product(*(range(len(g.words)) for g in groups)):
        work = tuple(g.words[k] for g, k in zip(groups, ix))
        bits, _ = model.body.named_draw(raw, (tau, work, ()))
        contracted = factor*sum(prod(tab[k] for tab, k in zip(tables, ix)) for tables in all_tables)
        native = trace_chain([
            native_term(holds(r, bits), len(r) == 1, int(j == ring.demand_after), ring.spacer,
                        "open" if j in opened else "closed") for j, r in enumerate(model.rows)])
        assert contracted == native
        count += 1
    return count


def marked_checks():
    rows, _, old, _ = fixture([(1, 1, 2), (-2, -1, -1)], [], 1, 1, 12319)
    checked = factors = decorated = private_atoms = 0
    rng = Random(22345)
    for pins in ({}, {old[0]: 1}):
        model = DispersedPassive.from_clauses(rows, 2, len(rows)//2, pins, 0)
        ring = model.ring
        assert set(raw_identifiers(rows)) == set(old)
        raw = sorted(set(range(model.raw_start, len(model.ports)))-model.disabled)
        mark = ring.n+ring.demand_after
        supports = [(), (raw[0],), (raw[0], 0), (raw[0], mark), (1, mark),
                    (raw[-1], 2, ring.n), (0, 2, ring.n+1, mark)]
        other = next(v for v in range(ring.n, model.raw_start) if v not in model.ports[raw[0]])
        supports.extend([(raw[0], other), tuple(raw)])
        private_atoms += work_coefficients(model, frozenset((raw[0], mark)))
        for sites in supports:
            c = frozenset(sites)
            coeff = model.activity(c)
            assert coeff*model.reference*(W**(ring.spacer+1)-1)**len(rows) == native_marked(model, c)
            pieces = components(model.ports, c)
            assert coeff == prod(model.activity(part) for part in pieces)
            factors += len(pieces) >= 2
            checked += 1
            if c and coeff:
                bits, spins = model.decorate(pieces, rng)
                assert all(bits[v] == value for v, value in pins.items())
                assert all(bits[v] == (j in c) for j, v in enumerate(model.body.selector_ids))
                assert len(spins) == (ring.spacer+1)*len(rows) and set(spins) <= set(COLORS)
                decorated += 1
        if not pins:
            i, j = raw
            assert j in model.ports[i]
            assert model.activity({i, j}) != model.activity({i})*model.activity({j})
        else:
            assert model.activity(model.disabled) == 0
        assert model.activity(frozenset(range(ring.n))) == 0
    return checked, factors, decorated, private_atoms


def literal_and_host_checks():
    rng = Random(9271)
    original = [(1, 1, -2), (1, -3, 3), (-4, 1, 2), (-2, -4, -3), (-1, -1, 3)]*3
    examined = sites = 0
    for repeat, coupling, seed in ((1, 2, 1756), (2, 1, 6313)):
        rows, clauses, old, _ = fixture(original, [], repeat, coupling, seed)
        model = DispersedPassive.from_clauses(rows, 3, 22, {old[0]: 1}, 1)
        ring, body = model.ring, model.body
        d = max(Counter(v for c in clauses for v in {abs(lit) for lit in c}).values())
        assert model.degree == d and set(body.parent_ids) == set(old)
        for _ in range(40):
            bits = {v: rng.randrange(2) for v in model.names}
            tau, raw = tuple(bits[v] for v in body.selector_ids), tuple(bits[v] for v in body.parent_ids)
            recovered = [model.group_at(g, raw).controls(tau, tuple(bits[v] for v in ids))
                         for g, ids in enumerate(body.work_ids)]
            assert [recovered[g][s] for g, s in ring.letters] == [holds(r, bits) for r in rows]
            examined += len(rows)
        for v, ns in enumerate(model.ports):
            zone = ns | {v}
            sels = sum(u < ring.n for u in zone)
            raws = sum(u >= model.raw_start for u in zone)
            spacers = len(zone)-raws-sels
            if v < ring.n:
                assert raws <= 3 and sels <= 9 and spacers <= (32*coupling+12)*repeat+2
            elif v < model.raw_start:
                assert raws <= 6 and sels <= 4 and spacers <= 20*repeat
            else:
                assert raws <= 2*d+1 and sels <= d+1 and spacers <= (10*d+2)*repeat
            sites += 1
    d, lam = 8900, F(1, 2**96)
    for J in (1, 2, 15, 80):
        a_theta = F(1, 100*(1+6*J)*1024)
        assert (2*d+1)*2*lam+(d+1)*lam+(10*d+2)*a_theta < F(1, 8)
        assert 6*2*lam+4*lam+20*a_theta < F(1, 8)
        assert 3*2*lam+9*lam+(32*J+12+F(2, 96))*a_theta < F(1, 8)
    return examined, sites


def full_inventory():
    rows, _, old, _ = fixture([(1, 1, 1)], [], 1, 1, 5512)
    full = DispersedPassive.from_clauses(rows, 2, 5, demand_step=0)
    n, k = full.ring.n, full.ring.spacer
    tabs = {(c, p, d): mul(private(c, p), bridge(k, d)) for c, p, d in product(BITS, repeat=3)}
    counts = [[0, 0], [0, 0]]
    tie_mass = 0
    for word in product(BITS, repeat=len(full.names)):
        bits = dict(zip(full.names, word))
        b = int(2*sum(bits[t] for t in full.body.selector_ids) > n)
        native = trace_chain([tabs[holds(r, bits), len(r) == 1, int(j == full.ring.demand_after)]
                              for j, r in enumerate(rows)])
        weight, rem = divmod(native, 3**len(rows))
        assert rem == 0
        counts[bits[old[0]]][b] += weight
        if 2*sum(bits[v] for v in full.body.selector_ids) == n:
            tie_mass += weight
    expected = list(map(sum, zip(*counts)))
    assert full.enumerate_sectors()[0] == expected
    tied = DispersedPassive.from_clauses(rows, 2, 5, demand_step=0, active_ties=True)
    assert tied.enumerate_sectors()[0] == [expected[0]-tie_mass, expected[1]+tie_mass]
    assert len(full.names) == 1+1+2*n
    for bit in BITS:
        pinned = DispersedPassive.from_clauses(rows, 2, 5, {old[0]: bit}, 0)
        assert pinned.weight_bounds(F(1, 8)) == (counts[bit][0],)*2
    assert full.weight_bounds(F(1, 8), full_on_no=True) == (sum(expected),)*2

    class Branch(Random):
        def __init__(self, first):
            super().__init__(7144+first)
            self.first = first

        def randrange(self, bound, *args):
            if self.first is not None:
                result, self.first = self.first, None
                assert bound == 1 << len(full.names)
                return result
            return super().randrange(bound, *args)

    assert F(expected[1], sum(expected)) > F(1, 1 << len(full.names))
    for initial in BITS:
        bits, spins = full.sample_full_on_no(Branch(initial))
        assert int(2*sum(bits[i] for i in full.body.selector_ids) > n) == 1-initial
        assert set(bits) == set(full.names) and len(spins) == (k+1)*len(rows)
    return 1 << len(full.names)


def threshold_control():
    floors = []
    for lam in (F(1, 8), F(1, 16), F(1, 32)):
        # A one-site flip in d positive unit gates; a connecting complementary tail is constant.
        step = (1+lam)/(1+lam**2)
        d, ratio = 0, lam
        while ratio <= 1:
            ratio *= step
            d += 1
        assert lam*step**(d-1) <= 1 < lam*step**d
        floors.append(d)
    for numerator in range(1, 25):
        w = F(numerator, 25)
        for e in (F(1, 8), F(1, 32)):
            a = min(w, e)
            C = w**2/a+(1-w)**2/(1-a)
            assert C >= 1 and (C == 1) == (w <= e)
            assert (abs(w-a)+abs((1-w)-(1-a)))/2 == max(0, w-e)
    return floors


if __name__ == "__main__":
    literal, sites = literal_and_host_checks()
    print(f"{literal} literal controls and {sites} closed neighborhoods", flush=True)
    marked, disconnected, draws, atoms = marked_checks()
    print(f"{marked} integer marked coefficients, {disconnected} disconnected, {atoms} marked private atoms, "
          f"{draws} decorated draws", flush=True)
    print(f"{full_inventory()} physical Boolean atoms, two pin counts and both clipped branches")
    print(f"High-reuse zero-reference thresholds {threshold_control()} and 48 clipped moments")
