"""Deterministic absolute partition bounds with local evidence on the original three-lap printing."""

from fractions import Fraction as F

from dense_lap_partition_count import marked_chart_interval, partition_interval
from four_phase_native_triangle_laps import PhaseGas
from four_phase_threshold_counts import _pins, phase_counts


def _marks(law, records, private):
    pinned = set(records) | {law.order[i] // 3 for i in private}
    seams = {law.order[(j + d) % law.length] // 3
             for j in range(0, law.length, law.n) for d in (-1, 0, 1)}
    return pinned, pinned | seams


def pinned_seam_payoff(law, records, private):
    """Average the actual join weights and the evidence together over the eight start flags."""
    pinned_mask = sum(1 << i for i in private)
    ones = sum(a << i for i, a in private.items())
    start_flips = [sum(((f >> j) & 1) << (j * law.n) for j in range(3)) for f in range(8)]

    def payoff(labels):
        if any(labels[v] // 8 != p for v, p in records.items()):
            return F(0)
        b, canonical_h = law.packed(labels)
        opened = law.weight(b, canonical_h, "open")
        total = F(0)
        for flip in start_flips:
            h = canonical_h ^ flip
            if not ((h ^ ones) & pinned_mask):
                total += law.weight(b, h, "printed") / opened
        return total / 8

    return payoff


def _planted_lower_bound(law, records, private):
    """The best printed retained atom obtained by overwriting a constant phase."""
    best = F(0)
    for phase in range(4):
        labels = [8 * records.get(v, phase) for v in range(law.n)]
        b, h = law.packed(labels)
        for i, bit in private.items():
            h = (h & ~(1 << i)) | (bit << i)
        best = max(best, law.weight(b, h, "printed"))
    return best / 8


def pinned_partition_interval(law, epsilon, records=None, private=None):
    """Return absolute native bounds on the promised cold order in exp(O(k)) poly(n,1/epsilon)."""
    epsilon = min(F(1), F(epsilon))
    if epsilon <= 0:
        raise ValueError("epsilon must be positive")
    if law.penalty != 256 or any(a or b for a, b in getattr(law, "helper_corners", ())):
        raise ValueError("the bound uses the original cold weight and positive helper clauses")
    records = _pins(records, law.n, 4)
    private = _pins(private, law.length, 2)
    if not records and not private:
        return partition_interval(law, epsilon)
    pinned, names = _marks(law, records, private)
    local_floor = (law.t / 2)**6 / 32
    evidence_floor = local_floor**len(pinned)
    surplus = F(4, 8**law.n)
    remainder = F(1, 32**law.n)
    # In planted units the full printed mass is at least one. Each exact raw
    # label has conditional probability at least local_floor under any exterior.
    average_floor = max(evidence_floor / 8, _planted_lower_bound(law, records, private))
    payoff = pinned_seam_payoff(law, records, private)
    gases = [PhaseGas(law, p) for p in range(4)]

    def enclose(cutoff, precision):
        intervals = [marked_chart_interval(gas, cutoff, precision, names, payoff) for gas in gases]
        lo = max(average_floor, sum(x for x, _ in intervals) - surplus)
        hi = sum(y for _, y in intervals) + remainder
        return 8*law.unit*lo, 8*law.unit*hi

    coarse = enclose(0, epsilon / 64)
    if coarse[1] <= (1+epsilon)*coarse[0]:
        return coarse
    if surplus + remainder > epsilon * average_floor / 16:
        weights = phase_counts(law, "printed", records, private)
        exact = law.unit * F(sum(weights.values()), law.integer_scale)
        return exact, exact

    join_floor = law.t**3 * ((1+law.t)/2)**6
    relative_scale = evidence_floor * join_floor / 2
    precision = epsilon * relative_scale / 32
    # Each binary bit of additional total component cutoff halves the omitted tail.
    cutoff = len(names)
    tail = F(1)
    while tail > precision:
        tail /= 2
        cutoff += 1
    lo, hi = enclose(cutoff, precision)
    if hi > (1+epsilon)*lo:
        raise ArithmeticError("marked gas intervals failed their promised relative width")
    return lo, hi
