"""Exact phase accounting and executable controls for the XOR padding transfer."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_padded_xor_physical_completion import finite_body, literal_rows
from exact_padded_old_transfer import (enumerate_sectors, make_exact_padded_sampler, old_loss, passes_verifier,
                                       phase_ratio_coin, physical_passive_old_draw, rare_active_probability,
                                       verified_choice)
from interior_selector_marginal import bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, DispersedRing
from physical_xor_parent_law import DecodedGateBody, ParentStage


def scalar_checks():
    checked = 0
    for n in (1, 2, 5, 8, 16, 96):
        delta = F(1, 1 << (3*n))
        for alpha, q in ((delta/2, F(1)), (delta, F(1)), (1-delta, F(55, 100)**(8*n)),
                         (1-F(52, 100)**n, F(1, 2)**(8*n)), (1-F(1, 2*F(41, 10)**n), F(0))):
            r = rare_active_probability(alpha, q, delta)
            assert 0 <= r <= 1
            for p0, p1 in product((F(0), F(1, 9), F(1, 2), F(1)), repeat=2):
                target = (1-alpha)*p0+alpha*p1
                normal = q*p0+(1-q)*target
                rare = (1-r)*p0+r*p1
                assert (1-delta)*normal+delta*rare == target
                checked += 1
    return checked


class TinyPair:
    """One old-only ring and its one-crossing padded ring, sharing the demand site."""
    old_ids = (1,)
    selector_ids = (3,)
    new_vertices = 1
    clearance = 0
    demand_after = 0

    def __init__(self):
        fixture = finite_body(0)
        self.padded_rows = tuple(literal_rows(fixture))
        self.bare_rows = tuple(row for (g, _), row in zip(fixture.stage.base.letters, self.padded_rows)
                               if g in (1, 2, 4, 5))

    def clamped(self, word, spacer, padded=True):
        x = word[1]
        fixture = finite_body(x)
        stage = fixture.stage
        old = stage.base
        keep = tuple(range(6)) if padded else (1, 2, 4, 5)
        positions = {g: i for i, g in enumerate(keep)}
        ring = DispersedRing(1, [old.groups[g] for g in keep],
                             [(positions[g], s) for g, s in old.letters if g in positions],
                             self.demand_after, spacer, old.penalty)
        count = 2 if padded else 1
        new_stage = ParentStage(ring, [stage.reads[g] for g in keep], count, {0: x})
        return DecodedGateBody(fixture.parent_ids[:count], fixture.selector_ids,
                               tuple(fixture.work_ids[g] for g in keep), new_stage)


def physical_checks():
    pair = TinyPair()
    rng = Random(16129)
    cells = []
    source = [(1,)]
    for padded, rows in ((False, pair.bare_rows), (True, pair.padded_rows)):
        cells_by_word = []
        total, words, good = enumerate_sectors(rows, (3,), (1,), 2, 0, rng,
                                              lambda w: old_loss(source, w) == 0)
        assert all(set(w) == {1} for w in words)
        # Obtain each of the two literal phase/word cells by an independent fixed-word
        # summation over the group's allowed private configurations.
        for x in BITS:
            stage = pair.clamped({1: x}, 2, padded).stage
            ring = stage.base
            tables = {(c, p, d): mul(private(c, p), bridge(2, d)) for c, p, d in product(BITS, repeat=3)}
            counts = [0, 0]
            for free in product(BITS, repeat=int(padded)):
                h = (x,)+free
                groups = [stage.parent_group(g, h) for g in range(len(ring.groups))]
                for b in BITS:
                    for local in product(*(group.words for group in groups)):
                        flags = [group.controls((b,), values) for group, values in zip(groups, local)]
                        counts[b] += trace_chain([tables[flags[g][s], groups[g].kind == "probe", j == 0]
                                                  for j, (g, s) in enumerate(ring.letters)])
            cells_by_word.append(tuple(m//3**len(rows) for m in counts))
        assert [sum(c[b] for c in cells_by_word)*3**len(rows) for b in BITS] == total
        assert sum(cells_by_word[1])*3**len(rows) == good
        cells.append(cells_by_word)

    calls = 0
    for x, b in product(BITS, repeat=2):
        padded = pair.clamped({1: x}, 2, True).stage
        old = pair.clamped({1: x}, 2, False).stage
        ratio = F(cells[1][x][b], cells[0][x][b])
        envelope = 4*ratio
        p = ratio / (envelope+ratio)
        for depth in (1, 2, 7, 17):
            finite = sum(p**j for j in range(1, depth+1))
            assert finite+p**(depth+1)/(1-p) == ratio/envelope
        for _ in range(3):
            assert isinstance(phase_ratio_coin(padded, old, b, envelope, rng), bool)
            calls += 1
    draw = make_exact_padded_sampler(pair, source, F(1, 4), 2,
                                      lambda rng: {1: rng.randrange(2)})
    for _ in range(6):
        bits, colors = draw(rng)
        assert set(bits) == set(range(1, 11)) and all(v in BITS for v in bits.values())
        assert len(colors) == 3*len(pair.padded_rows)
    return calls


def adversarial_no_control():
    from dispersed_passive_sat import DispersedPassive

    pair = TinyPair()
    # In addition to the positive old unit, print its negation as a second gate.
    # The self-equality makes the singleton selector recognizable by the row decoder.
    negated = [(-3, 3), (-11, -1, -1)]
    for tv, raw in product(BITS, repeat=2):
        bad = (tv, raw, 1-(tv & raw))
        negated.append(tuple(-v if bit else v for v, bit in zip((3, 1, 11), bad)))
    pair.padded_rows += tuple(negated)
    model = DispersedPassive.from_clauses(pair.padded_rows, 2, 0)
    assert model.degree <= 8900
    # Absorb the irrelevant per-edge ternary scale before comparing the two exact
    # enumerations for each old word; both use passive ties.
    rng = Random(159973)
    masses = []
    for x in BITS:
        pinned = DispersedPassive.from_clauses(pair.padded_rows, 2, 0, {1: x})
        by_phase, _ = pinned.enumerate_sectors()
        masses.append(by_phase)
    full, _, good = enumerate_sectors(pair.padded_rows, (3,), (1,), 2, 0, rng,
                                      lambda w: passes_verifier(w, {1}, ((1,), (-1,)), F(1, 2)))
    assert not good
    assert full == [sum(c[b] for c in masses)*3**len(pair.padded_rows) for b in BITS]
    total = sum(full)
    alpha = F(full[1], total)
    delta = (1+alpha)/2   # An explicit finite branch envelope for this weak control.
    t = rare_active_probability(alpha, F(1), delta)
    for x in BITS:
        p0, p1 = [F(masses[x][b], sum(c[b] for c in masses)) for b in BITS]
        assert (1-delta)*p0+delta*((1-t)*p0+t*p1) == (1-alpha)*p0+alpha*p1

    draw_passive = physical_passive_old_draw(pair, 2)
    bad_words = [{1: 0}, {1: 1}, {}, {1: 2}, None, {1: 0, 2: 1}]
    verified = 0
    def passing(word):
        nonlocal verified
        verified += 1
        return passes_verifier(word, {1}, ((1,), (-1,)), F(1, 2))

    def unreachable(_):
        raise AssertionError("NO word reached the unrestricted rejection branch")

    for candidate in bad_words:
        word = verified_choice(lambda r: candidate, passing, unreachable, draw_passive, rng)
        assert word.keys() == {1} and word[1] in BITS
    assert verified == 8*len(bad_words)
    return verified, len(bad_words)


if __name__ == "__main__":
    print(f"{scalar_checks()} exact residual identities across both promises.")
    print(f"{physical_checks()} actual ratio-coin calls, eight literal mass cells, sixteen odds tails, "
          "and six complete finite-ring draws.")
    attempts, passive = adversarial_no_control()
    print(f"{attempts} adversarial NO answers rejected; {passive} physical passive fallback draws, "
          "and two corrected center-word probabilities.")
