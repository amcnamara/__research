"""Full native importance costs for mixtures of squared failure-bit polynomials."""

from fractions import Fraction as F
from math import comb, isqrt, prod

from check_sat_loss_at_five_row_junctions import TRIPLES, local_weight, print_native
from failure_layer_polynomial_kernels import layer_optima, radialized_kernel
from parity_scores_at_five_row_junctions import thermal_table
from passive_packet_perfect_sample import weighted_index
from polynomial_tilts_for_independent_clauses import loss_weights


def clause_law(t, decorated):
    """Return failure probability and the satisfying-word second moment against uniform."""
    if not 0 < t <= 1:
        raise ValueError("expected a positive penalty weight at most one")
    h = thermal_table(decorated, F(t))
    total = sum(comb(3, i)*h[i] for i in range(1, 4))
    return h[0]/(h[0]+total), 7*sum(comb(3, i)*h[i]**2 for i in range(1, 4))/total**2


def importance_comparison(n, d, q):
    """Return a universal lower bound, attained upper cost, and uniform mixture's count law."""
    q = F(q)
    if not 0 <= q <= 1:
        raise ValueError("failure probability must lie in [0,1]")
    best = layer_optima(n, d)
    proposal = [F(0)] * (n+1)
    for k, (_, h) in enumerate(best):
        for j, mass in enumerate(radialized_kernel(n, d, k, h)):
            proposal[j] += mass / (n+1)
    target = [comb(n,k)*q**k*(1-q)**(n-k) for k in range(n+1)]
    lower = max(F(1), sum(mass**2 / hit for mass, (hit, _) in zip(target, best)))
    upper = sum(mass**2 / prob for mass, prob in zip(target, proposal))
    return lower, upper, tuple(proposal)


def projected_product_counts(n, d, q):
    """Rational degree-d truncation of the target product amplitude at p=1/8."""
    q = F(q)
    if not (n >= 1 and 0 <= d <= n and 0 < q < F(1, 8)):
        raise ValueError("expected 0 < q < 1/8 and 0 <= d <= n with positive size")
    # Approximate the one-site likelihood amplitude ratio sqrt(7q/(1-q)).
    odds = 7*q/(1-q)
    scale = 1 << (n + odds.denominator.bit_length())
    root = isqrt((scale**2 * odds.numerator) // odds.denominator)
    # Expand in elementary symmetric functions of 1-8I_i and truncate at d.
    coefficients = [(7*scale + root)**(d-j) * (scale-root)**j for j in range(d+1)]
    weights = loss_weights(n, coefficients)
    norm = sum(weights)
    return tuple(F(value, norm) for value in weights)


def radial_layer_reserve(n, d):
    """Mix the normalized radial evaluation kernels for all failure counts."""
    reserve = [F(0)] * (n+1)
    for k in range(n+1):
        for j, prob in enumerate(radialized_kernel(n, d, k, 0)):
            reserve[j] += prob/(n+1)
    return tuple(reserve)


def best_dyadic_count_mixture(n, q, primary, reserve):
    """Optimize the reserve share exactly over 1, 1/2, ..., 2^-n."""
    q = F(q)
    target = [comb(n, k)*q**k*(1-q)**(n-k) for k in range(n+1)]

    def evaluate(j):
        share = F(1, 1 << j)
        mixture = tuple((1-share)*a + share*b for a, b in zip(primary, reserve))
        cost = sum(prob**2 / mass for prob, mass in zip(target, mixture))
        return cost, share, mixture

    # The moment is convex in the reserve weight, so dyadic weights in order
    # have a single minimum (possibly tied). This search also covers d=0.
    left, right = 0, n
    while left < right:
        mid = (left+right)//2
        if evaluate(mid)[0] <= evaluate(mid+1)[0]:
            right = mid
        else:
            left = mid+1
    return evaluate(left)


def calibrated_projected_product(n, d, q):
    """Return the full moment, reserve weight and count law of the projected product mixture."""
    return best_dyadic_count_mixture(n, q, projected_product_counts(n, d, q), radial_layer_reserve(n, d))


def draw_native(weights, t, decorated, rng, *, retain_source=False):
    """Draw a full word of the connected native printing from an exchangeable failure-count law.

    Retaining the source fills each satisfied triple uniformly. Otherwise it is
    drawn from its target conditional given success. Both use exact native auxiliaries.
    """
    n = len(weights)-1
    t = F(t)
    if n < 1 or not 0 < t <= 1 or min(weights) < 0 or not any(weights):
        raise ValueError("expected positive size, valid count masses and a positive penalty")
    failed = set(rng.sample(range(n), weighted_index(weights, rng)))
    rows = [(3*i+1, 3*i+2, 3*i+3) for i in range(n)]
    anchor, _, blocks = print_native(rows, decorated)
    truth_weights = thermal_table(decorated, t)
    satisfying = [truth_weights[x.bit_count()] for x in range(1,8)]
    root = rng.randrange(2)
    word = root << (anchor-1)
    width = 7 if decorated else 5
    for i, block in enumerate(blocks):
        source = 0
        if i not in failed:
            source = rng.randrange(1,8) if retain_source else 1 + weighted_index(satisfying, rng)
        word |= source << (3*i)
        truths = tuple((source >> j) & 1 for j in range(3))
        joint = [t**(sum(bits) % 2 == 0) * prod(local_weight(a, b, t, decorated)
                                                for a, b in zip(truths, bits))
                 for bits in TRIPLES]
        differences = TRIPLES[weighted_index(joint, rng)]
        vertex = root
        for j, (a, b) in enumerate(zip(truths, differences)):
            packet = block[j*width:(j+1)*width]
            target_name, right_name, helper_name = -packet[0][1], packet[2][2], packet[4][2]
            target = vertex ^ b
            private = [t**(b*(1-r) + int(a == r == z == 0))
                       for r, z in ((0,0), (0,1), (1,0), (1,1))]
            r, z = divmod(weighted_index(private, rng), 2)
            word |= target << (target_name-1) | r << (right_name-1) | z << (helper_name-1)
            if decorated:
                y = weighted_index([t**int(vertex == target == bit) for bit in (0,1)], rng)
                word |= y << (packet[5][2]-1)
            vertex = target
        word |= rng.randrange(2) << (block[-4][2]-1)
    return word
