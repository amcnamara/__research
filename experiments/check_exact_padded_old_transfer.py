"""Exact phase accounting and executable controls for the XOR padding transfer."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_padded_xor_physical_completion import finite_body, literal_rows
from exact_padded_old_transfer import (enumerate_sectors, make_exact_padded_sampler, old_loss,
                                       phase_ratio_coin, rare_active_probability)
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


if __name__ == "__main__":
    print(f"{scalar_checks()} exact residual identities across both promises.")
    print(f"{physical_checks()} actual ratio-coin calls, eight literal mass cells, sixteen odds tails, "
          "and six complete finite-ring draws.")
