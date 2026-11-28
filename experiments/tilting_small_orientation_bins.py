"""Sample a cut-product menu on an implicitly indexed partition.

draw_target(rng) returns one exact target orientation. members_of(u) lists the
contents of u's bin. score(u, delta) gives a deterministic positive rational
within a factor 1+delta of the atom mass in either direction, with an arbitrary
common scale per bin. All calls in one proposed bin use the same precision.
The returned pair consists of left and right orientation labels; apply the
fixed complement map to the right label for the odd-matching output law.
"""

from fractions import Fraction
from functools import lru_cache
from math import isqrt
from random import Random, SystemRandom

from affine_physical_xor_path import local_interval
from disjoint_xor_parity_blocks import DisjointParityStage
from passive_packet_perfect_sample import coin, weighted_index
from xor_output_parity_path import ParityPath, ParityStage


def lower_root(value, degree, delta):
    """Round a positive rational's root down within a factor 1+delta."""
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value < Fraction(2)**exponent:
        exponent -= 1
    precision = delta.denominator.bit_length() - delta.numerator.bit_length() + 2
    unit = Fraction(2)**(exponent // degree - precision)
    scaled = value / unit**degree
    lo, hi = 1 << precision, 2 << precision
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree * scaled.denominator <= scaled.numerator:
            lo = mid
        else:
            hi = mid
    return lo * unit


def bin_trial(scores, max_size, delta):
    """Return the integer marginal weights and rational bin acceptance."""
    if not 0 < delta <= 1:
        raise ValueError("Root precision must lie in (0, 1]")
    if not 1 <= len(scores) <= max_size or any(x <= 0 for x in scores):
        raise ValueError("Supply a nonempty bounded bin of positive scores")
    total = sum(scores)
    weights = [lower_root((Fraction(x) / total)**2, 3, delta) for x in scores]
    tilt = lower_root(sum(weights)**3, 2, delta)
    scale = max(x.denominator for x in weights)
    integer_weights = [x.numerator * (scale // x.denominator) for x in weights]
    return integer_weights, tilt / (isqrt(max_size - 1) + 1)


def draw_pair(draw_target, members_of, score, max_size, epsilon, rng=None):
    """Sample exactly from a rational menu within 1+epsilon of the bin optimum."""
    epsilon = Fraction(epsilon)
    if not 0 < epsilon <= 1 or max_size < 1:
        raise ValueError("Require positive bin size and epsilon in (0, 1]")
    if rng is None:
        rng = SystemRandom()
    delta = epsilon / 32
    while True:
        seed = draw_target(rng)
        members = tuple(members_of(seed))
        if (len(members) > max_size or seed not in members
                or len(set(members)) != len(members)):
            raise ValueError("Invalid bin enumeration for the target draw")
        weights, acceptance = bin_trial([score(u, delta) for u in members], max_size, delta)
        if coin(acceptance, rng):
            left = members[weighted_index(weights, rng)]
            right = members[weighted_index(weights, rng)]
            return left, right


def prepare_odd_matching_draw(body, edge_pairs, members_of, max_size, epsilon, copies=24):
    """Return a sampler of named physical bits and colors for the tilted proposal.

    Edge endpoints use the stage's internal parent indices. Bit j of an
    orientation names the left parity in pair j. Unpaired edges, if any, stay
    free. Parent pins and the decoded private order are inherited from body.
    """
    pairs = tuple((tuple(sorted(left)), tuple(sorted(right))) for left, right in edge_pairs)
    odd = ((0, 1), (1, 0))
    coupled = DisjointParityStage(body.stage, [(pair, odd) for pair in pairs], copies)
    target = coupled.prepare_joint_sampler()
    left_groups = tuple(coupled.blocks[j][0] for j in range(len(pairs)))

    def draw_orientation(rng):
        _, outputs = target(rng)
        return sum((sum(outputs[g] for g in groups) % 2) << j
                   for j, groups in enumerate(left_groups))

    def individual_edges(left, right):
        if not all(isinstance(v, int) and 0 <= v < 1 << len(pairs) for v in (left, right)):
            raise ValueError("Orientation label outside the matched pairs")
        fixed = {}
        for j, (a, b) in enumerate(pairs):
            fixed[a] = (left >> j) & 1
            fixed[b] = 1 ^ ((right >> j) & 1)
        return ParityStage(body.stage, fixed, copies)

    @lru_cache(maxsize=max_size)
    def score(label, delta):
        return local_interval(individual_edges(label, label), delta)[0]

    def draw(rng=None):
        if rng is None:
            rng = SystemRandom()
        left, right = draw_pair(draw_orientation, members_of, score, max_size, epsilon, rng)
        return ParityPath(body, individual_edges(left, right)).prepare_sampler()(rng)

    return draw


def physical_controls():
    from check_affine_physical_xor_path import literal_weight, scattered
    from known_parent_xor_gas import DispersedRing
    from physical_xor_parent_law import DecodedGateBody, ParentStage

    # Restrict the dispersed three-edge fixture to two edges for a complete matching.
    original, rows, _ = scattered()
    base = original.stage.base
    keep = [g for g, reads in enumerate(original.stage.reads) if 3 not in reads]
    index = {g: i for i, g in enumerate(keep)}
    letters = [(index[g], slot) for g, slot in base.letters if g in index]
    rows = [row for row, (g, _) in zip(rows, base.letters) if g in index]
    ring = DispersedRing(base.n, [base.groups[g] for g in keep], letters, len(rows)//2,
                         base.spacer, base.penalty, base.demand_step)
    parents = ParentStage(ring, [original.stage.reads[g] for g in keep], 3, original.stage.pins)
    body = DecodedGateBody(original.parent_ids[:3], original.selector_ids,
                           tuple(original.work_ids[g] for g in keep), parents)

    # Reverse both endpoints and the two sides. Recover each physical output
    # parity independently from the signed printed identifiers.
    edges = ((2, 1), (1, 0))
    outputs = [[ids[0] for ids, reads in zip(body.work_ids, parents.reads)
                if set(reads) == set(edge)] for edge in edges]
    assert all(len(ids) == 2 for ids in outputs)
    seen = []

    def singleton(label):
        seen.append(label)
        return (label,)

    rng = Random(77)
    observed = set()
    draws = 0
    for max_size, members, count in [(1, singleton, 2), (2, lambda _: (0, 1), 8)]:
        draw = prepare_odd_matching_draw(body, [edges], members, max_size, 1, copies=2)
        for _ in range(count):
            bits, colors = draw(rng)
            z = tuple(bits[a] ^ bits[b] for a, b in outputs)
            if max_size == 1:
                assert z == (seen[-1], 1 ^ seen[-1])
            else:
                observed.add(z)
            fixed = dict(zip([tuple(sorted(e)) for e in edges], z))
            stage = ParityStage(parents, fixed, 2)
            parent_bits = tuple(bits[v] for v in body.parent_ids)
            tau = tuple(bits[v] for v in body.selector_ids)
            work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
            assert all(parent_bits[i] == b for i, b in parents.pins.items())
            assert stage.allowed(work) and len(colors) == len(letters) * (ring.spacer + 1)
            assert stage.atom_weight(parent_bits, (tau, work, colors)) == literal_weight(rows, ring, bits, colors)
            draws += 1
    assert any(left == right for left, right in observed)
    return draws


def controls():
    root_count = 0
    for delta in (Fraction(1, 32), Fraction(1, 503)):
        for rational in (Fraction(1, 2**800), Fraction(2**514 + 1, 17),
                         Fraction(5, 13), Fraction(1), Fraction(7, 2)):
            for degree in (2, 3):
                lower = lower_root(rational, degree, delta)
                assert lower**degree <= rational <= (lower * (1 + delta))**degree
                root_count += 1

    # Each positive cube gives an exact square escort weight. Bins of masses
    # 9+16, 25, and 1+4+4 each have a rational square root.
    roots = (3, 4, 5, 1, 2, 2)
    target = [Fraction(x**3, sum(y**3 for y in roots)) for x in roots]
    bins = ((0, 1), (2,), (3, 4, 5))
    index = {key: b for b in bins for key in b}
    g = [isqrt(sum(roots[i]**2 for i in b))**3 for b in bins]
    optimal = Fraction(sum(g), sum(x**3 for x in roots))**2
    comparisons = draws = 0
    for epsilon in (Fraction(1, 16), Fraction(1)):
        delta = epsilon / 32
        for phase in range(3):
            def score(i, requested):
                assert requested == delta
                scale = 3**(11 * index[i][0] + phase)
                error = (1 + delta)**((i + phase) % 3 - 1)
                return scale * target[i] * error

            trials = [bin_trial([score(i, delta) for i in b], 3, delta) for b in bins]
            chart_weights = [sum(target[i] for i in b) * a for b, (_, a) in zip(bins, trials)]
            total = sum(chart_weights)
            cost = Fraction(0)
            for b, chart_mass, (weights, acceptance) in zip(bins, chart_weights, trials):
                assert acceptance <= 1
                assert (2 * acceptance)**2 * (1 + delta)**5 >= 1
                for i, weight in zip(b, weights):
                    proposal = chart_mass / total * Fraction(weight, sum(weights))**2
                    cost += target[i]**2 / proposal
                    comparisons += 1
            assert optimal <= cost <= (1 + epsilon) * optimal
            rng = Random(104 + phase)
            for _ in range(24):
                left, right = draw_pair(
                    lambda generator: weighted_index([x**3 for x in roots], generator),
                    index.__getitem__, score, 3, epsilon, rng)
                assert index[left] == index[right]
                draws += 1
    physical_draws = physical_controls()
    print(f"{root_count} exact root brackets, {comparisons} diagonal probabilities, "
          f"6 optimal moment comparisons, {draws} paired draws, "
          f"and {physical_draws} named physical draws and atom weights.")


if __name__ == "__main__":
    controls()
