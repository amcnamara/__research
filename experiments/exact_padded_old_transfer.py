"""Transfer a same-instance exact unpadded sampler to its buffered XOR-padded ring."""

from collections.abc import Mapping
from fractions import Fraction as F
from itertools import product
from random import SystemRandom

from dispersed_passive_sat import DispersedPassive
from interior_selector_marginal import bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, chart_selector, scaled_coin
from padded_old_marginals import phase_score, required_clearance
from passive_packet_perfect_sample import coin


def allowed(stage, phase, gas, rng):
    """Accept the sector's canonical majority after the capped-gas race."""
    components = gas.sample(gas.host, rng)
    tau, _ = stage.base.objects(phase, frozenset().union(*components))
    return phase == int(2*sum(tau) > len(tau))


def phase_tag(stage, rng):
    gases = tuple(stage.gas(b) for b in BITS)
    choose = chart_selector(gases, tuple(stage.reference(b) for b in BITS))
    while True:
        b = choose(rng)
        if allowed(stage, b, gases[b], rng):
            return b


def odds_coin(mass_coin, rng):
    """Return odds p/(1-p) for an exact p-coin with p at most 1/5."""
    while scaled_coin(F(2), mass_coin, F(1, 2), rng):
        if rng.randrange(2) == 0:
            return True
    return False


def phase_ratio_coin(padded, old, phase, envelope, rng):
    """Return W_P/(envelope*W_U) using clamped weights of the same canonical phase."""
    stages = (padded, old)
    gases = tuple(stage.gas(phase) for stage in stages)
    masses = tuple(stage.scale*stage.reference(phase) for stage in stages)
    choose = chart_selector(gases, (masses[0], envelope*masses[1]))

    def padded_wins():
        while True:
            i = choose(rng)
            if allowed(stages[i], phase, gases[i], rng):
                return i == 0

    return odds_coin(padded_wins, rng)


def old_loss(source, bits):
    return sum(not any(bits[abs(v)] == (v > 0) for v in row) for row in source)


def enumerate_sectors(rows, selectors, old_ids, spacer, demand_after, rng, passes=None):
    """Stream both phase weights, one conditional old word per phase and the pass mass."""
    names = sorted({abs(v) for row in rows for v in row})
    site = {v: i for i, v in enumerate(names)}
    tau = [site[v] for v in selectors]
    literals = [[(site[abs(v)], int(v > 0)) for v in row] for row in rows]
    transfers = {(value, probe, shift): mul(private(value, probe), bridge(spacer, shift))
                 for value, probe, shift in product(BITS, repeat=3)}
    shape = [(len(row) == 1, j == demand_after) for j, row in enumerate(rows)]
    totals = [0, 0]
    words = [None, None]
    pass_mass = 0
    for values in product(BITS, repeat=len(names)):
        word = {v: values[site[v]] for v in old_ids}
        b = int(2*sum(values[i] for i in tau) > len(tau))
        cs = [any(values[i] == h for i, h in row) for row in literals]
        mass = trace_chain([transfers[c, probe, shift] for c, (probe, shift) in zip(cs, shape)])
        totals[b] += mass
        if rng.randrange(totals[b]) < mass:
            words[b] = word
        if passes is not None and passes(word):
            pass_mass += mass
    return totals, words, pass_mass


def rare_active_probability(alpha, miss, delta):
    """Probability assigned to the padded active phase within the enumerating branch."""
    return alpha*(1 + (1-delta)*miss/delta)


def passes_verifier(word, sites, source, gap):
    return (isinstance(word, Mapping) and word.keys() == sites
            and all(value in BITS for value in word.values())
            and 2*old_loss(source, word) < gap*len(source))


def verified_choice(propose, passes, unrestricted, passive, rng):
    for _ in range(8):
        if passes(propose(rng)):
            return unrestricted(rng)
    return passive(rng)


def physical_passive_old_draw(pair, spacer):
    model = DispersedPassive.from_clauses(pair.padded_rows, spacer, pair.demand_after)
    if model.degree > 8900:
        raise ValueError("the YES-only transfer requires padded distinct-clause degree at most 8,900")

    def draw(rng):
        bits, _ = model.sample_passive(rng)
        return {v: bits[v] for v in pair.old_ids}
    return draw


def make_exact_padded_sampler(pair, source, gap, spacer, unpadded_draw, *, exact_only_on_yes=False):
    """Prepare an exact full draw for the buffered PairedRings construction.

    source is the signed original logical clause list in its printed gauge and gap its
    guaranteed NO loss fraction. unpadded_draw(rng) gives fresh independent old words
    on pair.bare_rows. Both rings use common original strengths certified for both gaps.
    With exact_only_on_yes=True it suffices that proposals follow the old law on YES
    and have polynomial mean runtime on NO. Then the padded source needs distinct-clause
    degree at most 8,900. Invalid word-shaped responses fail the verification step.
    The canonical family has sufficient buffer at all sufficiently large input sizes.
    """
    source = tuple(map(tuple, source))
    gap = F(gap)
    sites = set(pair.old_ids)
    if not source or not 0 < gap <= 1 or {abs(v) for row in source for v in row} != sites:
        raise ValueError("expected the original nonempty clause list and its positive gap")
    n = len(pair.selector_ids)
    delta = F(1, 1 << (3*n))
    exhaustive = n < 16 or pair.clearance < required_clearance(pair.new_vertices)

    def passes(word):
        return passes_verifier(word, sites, source, gap)

    def enumerate_ring(padded, rng):
        rows = pair.padded_rows if padded else pair.bare_rows
        return enumerate_sectors(rows, pair.selector_ids, pair.old_ids, spacer,
                                 pair.demand_after, rng, None if padded else passes)

    if not exhaustive:
        first = pair.old_ids[0]
        repeat = sum(len(row) == 2 and -first in row for row in pair.bare_rows)
        if not repeat:
            raise ValueError("original raw pin not found")
        spread = 2*F(342, 341)**(4*repeat)
        representative = dict.fromkeys(pair.old_ids, 0)
        bare = pair.clamped(representative, spacer, False).stage
        padded = pair.clamped(representative, spacer).stage
        envelopes = [8*spread*F(phase_score(padded, b), phase_score(bare, b)) for b in BITS]

    def reject_to_target(passive_only, rng):
        envelope = envelopes[0] if passive_only else max(envelopes)
        while True:
            word = unpadded_draw(rng)
            old_stage = pair.clamped(word, spacer, False).stage
            phase = phase_tag(old_stage, rng)
            if passive_only and phase:
                continue
            new_stage = pair.clamped(word, spacer).stage
            if phase_ratio_coin(new_stage, old_stage, phase, envelope, rng):
                return word

    if not exhaustive:
        passive = physical_passive_old_draw(pair, spacer) if exact_only_on_yes else (
            lambda rng: reject_to_target(True, rng))

    def draw(rng=None):
        rng = SystemRandom() if rng is None else rng
        if exhaustive or coin(delta, rng):
            weights, words, _ = enumerate_ring(True, rng)
            alpha = F(weights[1], sum(weights))
            if exhaustive:
                probability = alpha
            else:
                old_weights, _, good = enumerate_ring(False, rng)
                miss = (1-F(good, sum(old_weights)))**8
                probability = rare_active_probability(alpha, miss, delta)
            word = words[int(coin(probability, rng))]
        else:
            word = verified_choice(unpadded_draw, passes, lambda r: reject_to_target(False, r),
                                   passive, rng)
        return pair.clamped(word, spacer).prepare_sampler()(rng)

    return draw
