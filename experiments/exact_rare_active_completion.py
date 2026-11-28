"""Exact mixture with a certified rare active phase on a packet-ordered physical ring."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from interior_selector_marginal import bridge, mul, private, trace_chain
from passive_clause_packet_controls import printed_rows, truths
from passive_packet_perfect_sample import PacketRing, coin

BITS = (0, 1)


def rare_rescue(eps, passive_draw, enumerate_active_and_total, rng):
    """Draw the full law given P(active) <= eps and an exact passive sampler.

    The zero-argument enumerator returns active mass, total mass, and a callable
    that draws the exact conditional active sample. Each draw callable takes rng.
    """
    eps = F(eps)
    if not 0 <= eps <= 1:
        raise ValueError("the phase probability envelope must lie in [0, 1]")
    if eps and coin(eps, rng):
        active, total, active_draw = enumerate_active_and_total()
        if not 0 <= active <= total or total <= 0:
            raise ValueError("invalid active and total masses")
        ratio = F(active, total)
        if ratio > eps:
            raise ValueError("the certified active probability envelope was exceeded")
        if active and coin(ratio/eps, rng):
            return active_draw(rng)
    return passive_draw(rng)


def grouped_phase_masses(ring, raw_pins, tie_phase=None):
    """Enumerate both masses. A selected active draw makes a second streaming pass."""
    if any(i not in range(ring.n) or b not in BITS for i, b in raw_pins.items()):
        raise ValueError("invalid raw pin")
    center = frozenset(i for i, bit in raw_pins.items() if bit)
    free = [i for i in range(ring.n) if i not in raw_pins]

    def entries(active_only=False):
        for tau in product(BITS, repeat=ring.N):
            margin = 2*sum(tau)-ring.N
            active = margin > 0 or (margin == 0 and tie_phase is not None and bool(tie_phase(tau)))
            if active_only and not active:
                continue
            base = center | {ring.n+i for i, bit in enumerate(tau) if bit}
            for word in product(BITS, repeat=len(free)):
                occupied = base | {v for v, bit in zip(free, word) if bit}
                yield active, occupied, ring.mass(occupied, summed_cuts=True)

    total = active_mass = 0
    for active, _, mass in entries():
        total += mass
        if active:
            active_mass += mass

    def draw_active(rng):
        if active_mass == 0:
            raise ValueError("the active conditional has zero mass")
        offset = rng.randrange(active_mass)
        for _, occupied, mass in entries(active_only=True):
            if offset < mass:
                return ring.complete(occupied, rng)
            offset -= mass
        raise AssertionError("active masses changed during enumeration")

    return active_mass, total, draw_active


def exact_routes():
    """Enumerate every small integer coin, including when the envelope is sharp."""
    class NeedCoin(Exception):
        pass

    class Coins:
        def __init__(self, path):
            self.path = iter(path)

        def randrange(self, limit):
            try:
                return next(self.path)
            except StopIteration:
                raise NeedCoin(limit)

    leaves = 0
    for passive, active, eps in [((3, 2), (1, 2), F(1, 2)), ((1, 2), (1,), F(1, 4)),
                                  ((1, 2), (1,), F(1)), ((1, 2), (), F(1, 8)),
                                  ((1, 2), (), F(0)), ((1,), (2,), F(3, 4)),
                                  ((), (1, 2), F(1))]:
        probabilities = defaultdict(F)
        calls = defaultdict(F)

        def draw(weights, label, rng):
            index = rng.randrange(sum(weights))
            for j, mass in enumerate(weights):
                if index < mass:
                    return label, j
                index -= mass
            raise AssertionError("missing mass")

        def visit(path, probability):
            nonlocal leaves
            log = []

            def enumerate_both():
                log.append("enumerate")

                def draw_active(rng):
                    log.append("active")
                    return draw(active, "a", rng)

                return sum(active), sum(active+passive), draw_active

            try:
                outcome = rare_rescue(eps, lambda rng: draw(passive, "p", rng),
                                      enumerate_both, Coins(path))
            except NeedCoin as ex:
                limit, = ex.args
                for i in range(limit):
                    visit(path+(i,), probability/limit)
                return
            assert log.count("enumerate") <= 1
            assert ("enumerate" in log) == (bool(eps) and path[0] < eps.numerator)
            calls["enumerate"] += probability*log.count("enumerate")
            calls["active"] += probability*log.count("active")
            probabilities[outcome] += probability
            leaves += 1

        visit((), F(1))
        total = sum(active+passive)
        assert calls == {"active": F(sum(active), total), "enumerate": eps}
        assert probabilities == {(phase, i): F(mass, total)
                                 for phase, weights in (("a", active), ("p", passive))
                                 for i, mass in enumerate(weights)}
    return leaves


def native_ring():
    clauses = ((1,), (-1, 2))
    ring = PacketRing.from_clauses(2, clauses, 1, 1, 1)
    equality = [tuple(v-ring.n for v in b.sites) for b in ring.blocks if b.kind == "equality"]
    rng = Random(83563)
    rows, words = {}, 0
    for tau in product(BITS, repeat=ring.N):
        for last in BITS:
            raw = (0, last)
            total = 0
            for aux in product(BITS, repeat=len(clauses)+ring.N):
                body = [int(tau[i] or not x) for i, x in enumerate(raw)]
                for j, clause in enumerate(clauses):
                    body.extend(printed_rows(tau[ring.n+j], aux[j], truths(clause, raw)))
                body.extend(int(t or not y) for t, y in zip(tau, aux[len(clauses):]))
                for i, j in equality:
                    body.extend((int(not tau[i] or tau[j]), int(not tau[j] or tau[i])))
                matrices = [mul(private(c), bridge(1)) for c in body]
                matrices.append(mul(private(tau[0], True), bridge(1, 1)))
                total += trace_chain(matrices)
                words += 1
            rows[raw, tau] = total

    samples = mixture_draws = 0
    for ties in (None, lambda tau: tau[0]):
        def in_active(tau):
            margin = 2*sum(tau)-ring.N
            return margin > 0 or (margin == 0 and ties is not None and ties(tau))

        active, total, draw_active = grouped_phase_masses(ring, {0: 0}, ties)
        assert total == sum(rows.values())
        assert active == sum(w for (_, tau), w in rows.items() if in_active(tau))
        for _ in range(12):
            raw, tau, aux, colors = draw_active(rng)
            assert (raw, tau) in rows and in_active(tau) and raw[0] == 0
            assert len(aux) == ring.N + len(clauses) and colors
            samples += 1

        def draw_passive(rng):
            offset = rng.randrange(total-active)
            for (x, t), w in rows.items():
                if in_active(t):
                    continue
                if offset < w:
                    occupied = frozenset(i for i, bit in enumerate(x+t) if bit)
                    return ring.complete(occupied, rng)
                offset -= w
            raise AssertionError("passive table exhausted")

        eps = F(1, 2) if 2*active <= total else F(1)
        seen = set()
        for _ in range(24):
            raw, tau, aux, colors = rare_rescue(
                eps, draw_passive, lambda: grouped_phase_masses(ring, {0: 0}, ties), rng)
            assert (raw, tau) in rows and len(aux) == ring.N+len(clauses) and colors
            seen.add(bool(in_active(tau)))
            mixture_draws += 1
        assert seen == {False, True}
    return words, samples, mixture_draws


def original_odds():
    # Old m before the two-copy lift.  g <= (1/32)/7 and N <= 224m.
    gap_max, N_per_m = F(1, 224), 224
    log_cost = 96/gap_max
    assert 4 * F(101, 100) * (1+F(1, 6400)) < F(41, 10) < 2**3
    assert log_cost / (8*N_per_m) == 12
    assert log_cost / (16*N_per_m) == 6
    # Zero has v >= m/8 and w=0. Every port word with j<=m/32
    # has v-w >= (m/8-j)-j >= m/16.
    assert F(1, 8)-2*F(1, 32) == F(1, 16)
    # Taking eps=2^-3N covers up to 3N enumerated Boolean coordinates.
    assert F(1, 8)**37 * 2**(3*37) == 1


if __name__ == "__main__":
    original_odds()
    outcomes = exact_routes()
    words, draws, mixtures = native_ring()
    print(f"Verified {outcomes} exact random-choice paths, {words} microscopic Boolean words, "
          f"{draws} full active draws, {mixtures} full mixture draws under two tie rules, "
          "and the original-strength exponents.")
