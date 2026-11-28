"""Evaluate joint marked-gas log coefficients at a fixed parity word and certify finite-order fields."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations

from bounded_activity_chart_choice import rooted_sets
from fields_at_a_given_spacer_order import first_field, normalize_log


def subsets(vertices):
    values = sorted(vertices)
    for size in range(len(values)+1):
        for part in combinations(values, size):
            yield frozenset(part)


def component_products(ports, activity):
    """Memoize the full support weight from its disjoint occupied components."""
    @cache
    def support_weight(support):
        if not support:
            return F(1)
        frontier = frozenset({min(support)})
        component = frontier
        while frontier:
            frontier = (frozenset().union(*(ports[v] for v in frontier)) & support)-component
            component |= frontier
        return activity(component)*support_weight(support-component)
    return support_weight


def support_log_terms(ports, activity, degree):
    """Return the inclusion-exclusion log coefficients whose support is exactly the supplied set."""
    support_weight = component_products(ports, activity)

    @cache
    def induced_log(sites):
        poly = [F(0)]*(degree+1)
        for support in subsets(sites):
            poly[len(support)] += support_weight(support)
        return normalize_log(poly)

    def term(connected):
        size = len(connected)
        answer = [F(0)]*(degree+1)
        for child in subsets(connected):
            sign = (-1)**(size-len(child))
            series = induced_log(child)
            for j in range(size, degree+1):
                answer[j] += sign*series[j]
        return tuple(answer)
    return term


def connected_supports(ports, allowed, degree):
    """List small connected supports exactly once, at their least vertex."""
    graph = set(allowed)
    for v in sorted(allowed):
        for connected, _ in rooted_sets(ports, graph, v, degree):
            yield connected
        graph.remove(v)


def marked_log_series(ports, activity, degree, host=None):
    """Sum connected-support contributions to the exact normalized log of a capped chart."""
    if type(degree) is not int or degree < 0:
        raise ValueError("the retained degree must be a nonnegative integer")
    allowed = frozenset(range(len(ports))) if host is None else frozenset(host)
    if any(v not in range(len(ports)) for v in allowed):
        raise ValueError("unknown marked site")
    term = support_log_terms(ports, activity, degree)
    answer = [F(0)]*(degree+1)
    for connected in connected_supports(ports, allowed, degree):
        answer = [x+y for x, y in zip(answer, term(connected))]
    return tuple(answer)


def canonical_series(gas, selectors, phase, degree):
    """Enforce the true total majority when the requested order can see a wrong-majority support."""
    if type(degree) is not int or degree < 0 or selectors < 1 or phase not in (0, 1):
        raise ValueError("expected a nonnegative degree and a valid selector chart")
    if 2*degree < selectors or selectors == 1:
        return marked_log_series(gas.ports, gas.activity, degree)
    support_weight = component_products(gas.ports, gas.activity)
    poly = [F(1)]+[F(0)]*degree
    for j in range(1, min(degree, len(gas.ports))+1):
        for support in combinations(range(len(gas.ports)), j):
            flipped = sum(v < selectors for v in support)
            if 2*flipped < selectors or (2*flipped == selectors and phase == 0):
                poly[j] += support_weight(frozenset(support))
    return tuple(normalize_log(poly))


def syndrome_score(stage, phase, degree):
    """Reference weight and exact joint log coefficients on one fully prescribed syndrome."""
    if phase not in (0, 1) or any(x is None for x in stage.targets[:len(stage.edge_groups)]):
        raise ValueError("choose a phase and supply all path parities")
    gas = stage.gas(phase)
    return stage.reference(phase), canonical_series(gas, stage.base.n, phase, degree)


def depth_for_log_error(site_count, tolerance):
    """Use |t|=2 and the canonical chart bound |log(W(t)/W_ref)| <= site_count+1."""
    tolerance = F(tolerance)
    if site_count < 1 or not 0 < tolerance <= 1:
        raise ValueError("expected a nonempty host and positive log tolerance at most one")
    ratio = F(site_count+1, 1)/tolerance
    depth = max(0, ratio.numerator.bit_length()-ratio.denominator.bit_length())
    return depth+int(2**depth < ratio)


def field_certificate(degree, coupling, *, repeats=None):
    """Return sufficient rational tests for a phase-conditional hidden field and sharp moment rate."""
    ell = degree+1
    a = 200000*ell if repeats is None else repeats
    if (type(degree) is not int or degree < 1 or coupling < 15 or coupling % 5 or a % (2*ell)
            or a < 200000*ell):
        raise ValueError("use integral positive order, long enough equalities, and the certified work inventory")
    theta = F(3, 1024**(coupling+1)-1)
    xi = F(1, 2**(96*ell*(2*coupling//5-5)))
    zeta = 1204*xi+(8072*a+max(2016*a, (32*coupling+1010)*a+2))*theta
    delta = 120*xi+1008*a*theta
    signal = first_field(ell)*theta**ell
    one_spin_error = 6*(2**19*xi+16*delta*(16*zeta)**ell)
    selector_log_range_per_spin = 6*2**20*xi
    tie_margin = signal/32
    entropy_per_spin = tie_margin**2/8
    return dict(theta=theta, xi=xi, zeta=zeta, delta=delta, signal=signal, error=one_spin_error,
                selector_range=selector_log_range_per_spin, entropy=entropy_per_spin,
                certified=(zeta < F(1, 64) and delta < F(1, 64)
                           and one_spin_error <= signal/8
                           and selector_log_range_per_spin <= entropy_per_spin/4))
