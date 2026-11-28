"""Deterministic printed partition enclosures on the two unsigned three-lap wall promises."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from bounded_activity_chart_choice import rooted_sets
from four_phase_native_triangle_laps import PhaseGas, SUPPORT_RATE, VACANCY_WIDTH
from four_phase_threshold_counts import phase_counts
from walls_on_three_frustrated_triangle_laps import PATTERNS


def _accuracy(epsilon):
    epsilon = F(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("relative accuracy must be in (0, 1]")
    return epsilon


def _unsigned(law):
    if law.penalty != 256 or any(a or b for a, b in getattr(law, "helper_corners", ())):
        raise ValueError("the count requires the original 256-bit penalty and positive helper clauses")


def endpoint_names(law):
    """Distinct names at the first, second and last slot of each lap."""
    return tuple(sorted({law.order[start + offset] // 3
                         for start in range(0, law.length, law.n)
                         for offset in (0, 1, law.n - 1)}))


def seam_average(law, labels):
    """Exact printed/open factor averaged over three fair starts, using only endpoint labels.

    labels can be a full sequence or a mapping on the distinct endpoint names.
    The two outgoing packet corners at each join determine its helper weights.
    The incoming start flags in labels are summed out.
    """
    def bits(i):
        label = labels[law.order[i] // 3]
        lane = i // law.n
        b = PATTERNS[label // 8][lane] ^ (i & 1)
        return b, 1 ^ b ^ ((label >> lane) & 1)

    half_helper = (1 + law.t) / 2
    corners = getattr(law, "helper_corners", None)
    average = F(1)
    for start in range(0, law.length, law.n):
        before = (start - 1) % law.length
        before_b, before_h = bits(before)
        start_b, _ = bits(start)
        _, after_h = bits(start + 1)
        incoming_corner = corners[before] if corners is not None else (0, 0)
        outgoing_corner = corners[start] if corners is not None else (0, 0)
        total = F(0)
        for start_h in (0, 1):
            charge = law.t if start_h == start_b else 1
            if start_b == before_b:
                charge = law.half_wall
            incoming = (before_h, start_h) == incoming_corner
            outgoing = (start_h, after_h) == outgoing_corner
            total += charge * half_helper**(incoming + outgoing)
        average *= total / 2
    return average


def gas_partition_interval(gas, graph, epsilon):
    """Telescope certified insertion ratios, in units of the gas's empty configuration."""
    if isinstance(gas, PhaseGas) and gas.law.penalty < 256:
        raise ValueError("the triangle gas insertion bounds require a penalty of at least 256 bits")
    epsilon = _accuracy(epsilon)
    graph = frozenset(graph)
    if not graph <= gas.host:
        raise ValueError("the induced graph must lie within the gas host")
    if not graph:
        return F(1), F(1)
    width = epsilon / (2 * len(graph))
    lo = hi = F(1)
    for v in sorted(graph):
        a, b = gas.bounds(graph, v, width)
        lo *= a
        hi *= b
        graph = graph - {v}
    return lo, hi


def _marked_inputs(gas, cutoff, names):
    _unsigned(gas.law)
    if not isinstance(cutoff, int) or cutoff < 0:
        raise ValueError("the component cutoff must be a nonnegative integer")
    names = frozenset(names)
    if any(v not in range(gas.law.n) for v in names):
        raise ValueError("marked names must be in the original host")
    return gas.host & names


def _retained_interval(gas, cutoff, epsilon, names, payoff, *, total_budget):
    """Sum configurations surviving a bound on the marked components."""
    epsilon = _accuracy(epsilon)
    marked = _marked_inputs(gas, cutoff, names)
    n = gas.law.n
    base = gas.baseline

    @lru_cache(maxsize=512)
    def interior(graph):
        return gas_partition_interval(gas, graph, epsilon)

    @lru_cache(maxsize=512)
    def decorations(component):
        sites = sorted(component)
        visible = [(i, v) for i, v in enumerate(sites) if v in marked]
        # Sum interior labels before assigning the next marked component.
        grouped = defaultdict(F)
        for labels in product(*(gas.options[v] for v in sites)):
            assignment = tuple((v, labels[i]) for i, v in visible)
            grouped[assignment] += gas.decoration_weight(sites, labels)
        return tuple(grouped.items())

    lower = upper = F(0)
    # Component neighborhoods deleted in one branch stay at baseline. The stack
    # avoids a recursion-depth limit when a payoff reads many distinct names.
    stack = [(gas.host, marked, cutoff, F(1), ())]
    while stack:
        graph, pending, budget, coefficient, assigned = stack.pop()
        if not pending or not budget:
            labels = [base] * n
            for v, a in assigned:
                labels[v] = a
            factor = F(payoff(labels))
            if not 0 <= factor <= 1:
                raise ValueError("a marked payoff must be in [0,1]")
            if factor:
                a, b = interior(graph - pending)
                lower += coefficient * factor * a
                upper += coefficient * factor * b
            continue
        root = min(pending)
        stack.append((graph - {root}, pending - {root}, budget, coefficient, assigned))
        for component, boundary in rooted_sets(gas.ports, graph, root, min(budget, n // 2)):
            removed = component | boundary
            remaining_budget = budget - len(component) if total_budget else budget
            for labels, mass in decorations(component):
                if mass:
                    stack.append((graph - removed, pending - removed, remaining_budget,
                                  coefficient * mass, assigned + labels))
    return lower, upper


def retained_seam_interval(gas, cutoff, epsilon):
    """Seam-weighted gas mass retaining each endpoint component of size at most cutoff."""
    return _retained_interval(gas, cutoff, epsilon, endpoint_names(gas.law),
                              lambda labels: seam_average(gas.law, labels), total_budget=False)


def _root_tail(gas, cutoff):
    """Upper bound for the probability that a rooted component has size above cutoff."""
    cap = min(gas.law.n // 2, len(gas.host))
    if cutoff >= cap:
        return F(0)
    # Every nonempty component costs a full energy unit. A changed geometry
    # touches two nonconstant laps; otherwise an interior private error is paid.
    # Up through size 18 use this 256-bit cost, beyond it sum the geometric tail.
    small = sum(36**(s - 1) * 31**s for s in range(cutoff + 1, min(18, cap) + 1))
    first = max(cutoff, 18)
    large = SUPPORT_RATE * (36 * SUPPORT_RATE)**first / (1 - 36 * SUPPORT_RATE) if first < cap else 0
    crude = SUPPORT_RATE * (36 * SUPPORT_RATE)**cutoff / (1 - 36 * SUPPORT_RATE)
    return min(crude, small * gas.law.t + large)


def seam_chart_interval(gas, cutoff, epsilon, *, gas_interval=None):
    """Full canonical chart with printed seam averaged over starts, including omitted tails.

    epsilon controls the induced partition evaluations. The resulting width also
    depends on the supplied cutoff. The n/2 cap and original wall promises apply.
    """
    lo, hi = retained_seam_interval(gas, cutoff, epsilon)
    if gas_interval is None:
        gas_interval = gas_partition_interval(gas, gas.host, epsilon)
    marked = gas.host.intersection(endpoint_names(gas.law))
    tail = len(marked) * _root_tail(gas, cutoff)
    return lo, min(gas_interval[1], hi + tail * gas_interval[1])


def marked_chart_interval(gas, cutoff, epsilon, names, payoff):
    """Full chart for a [0,1] payoff reading named labels, with a TOTAL size budget.

    The callback receives a full label list; only values on its named sites are
    specified. Sites off the induced host take their baseline values.
    """
    names = _marked_inputs(gas, cutoff, names)
    lo, hi = _retained_interval(gas, cutoff, epsilon, names, payoff, total_budget=True)
    if not names or cutoff >= len(gas.host):
        return lo, hi
    # Tilting all components touching a named vertex by 2^size costs at most
    # exp(k * 2r/(1-72r)) <= 2^k in expectation under the unrestricted gas.
    k = len(names)
    moment_tail = F(2)**(k - cutoff)
    union_tail = k * _root_tail(gas, cutoff // k)
    _, gas_hi = gas_partition_interval(gas, gas.host, epsilon)
    return lo, min(gas_hi, hi + min(moment_tail, union_tail) * gas_hi)


def combine_chart_intervals(law, seam_intervals, gas_intervals):
    """Absolute printed native bounds from four unrestricted chart and seam enclosures."""
    _unsigned(law)
    seams = tuple(seam_intervals)
    gases = tuple(gas_intervals)
    if len(seams) != 4 or len(gases) != 4:
        raise ValueError("supply four seam intervals and four gas intervals")
    if any(not 0 <= a <= b for a, b in (*seams, *gases)):
        raise ValueError("invalid chart interval")
    n = law.n
    # A fixed support of size s has weight <= r^s, so this is an absolute
    # bound on each chart's non-majority part, also after imposing the seam.
    excess = (1 << n) * SUPPORT_RATE**(n // 2)
    lower = sum(max(F(0), sl - min(excess, gz * 2 * VACANCY_WIDTH))
                for (sl, _), (_, gz) in zip(seams, gases))
    upper = sum(hi for _, hi in seams) + F(1, 32**n)
    scale = 8 * law.unit
    return max(law.unit, scale * lower), scale * upper


def _exact_partition(law):
    mass = sum(phase_counts(law, "printed").values())
    exact = law.unit * F(mass, law.integer_scale)
    return exact, exact


def partition_interval(law, epsilon):
    """Absolute deterministic relative FPTAS at the unsigned, 256-bit wall promises.

    A returned pair (lo, hi) satisfies 0 < lo <= Z_native <= hi <= (1+epsilon)*lo.
    The named order is supplied under the two wall hypotheses, without a recognition step.
    """
    _unsigned(law)
    epsilon = _accuracy(epsilon)
    n = law.n
    # All four absolute surplus bounds and the uncharted remainder are
    # exponentially small. At this precision 4^n is polynomial in 1/epsilon.
    absolute_slack = 4 * (1 << n) * SUPPORT_RATE**(n // 2) + F(1, 32**n)
    if epsilon <= 64 * absolute_slack:
        return _exact_partition(law)
    gases = [PhaseGas(law, p) for p in range(4)]
    width = epsilon / 16
    gas_intervals = [gas_partition_interval(g, g.host, width) for g in gases]
    cutoff = 0
    while True:
        seams = [seam_chart_interval(g, cutoff, width, gas_interval=z)
                 for g, z in zip(gases, gas_intervals)]
        lo, hi = combine_chart_intervals(law, seams, gas_intervals)
        if hi <= (1 + epsilon) * lo:
            return lo, hi
        # Cutoff zero often certifies the answer, since even a singleton pays
        # a full cold unit. Doubling cannot exceed twice the first sufficient cutoff.
        if cutoff >= n // 2:
            raise ArithmeticError("complete boundary enumeration failed the promised error bound")
        cutoff = min(n // 2, max(1, 2 * cutoff))
