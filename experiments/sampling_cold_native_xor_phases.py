"""Exact classical draws and deterministic amplitude conditionals for cold signed XOR packets."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from affine_product_side_search import solve_rows
from bounded_activity_chart_choice import insertion_ratio, partition_bounds, rooted_sets
from passive_packet_perfect_sample import perfect_gas
from residual_loss_after_xor_extraction import extract_packets
from signed_pair_summaries_on_affine_sat import clauses_for
from uniform_xor_packet_failures import finite_scopes, image_words


ENVELOPE = F(1, 1 << 28)


def set_mask(sites):
    return sum(1 << site for site in sites)


def printed_packets(clauses):
    clauses = tuple(clauses)
    system = extract_packets(clauses)
    if system.residual or len(clauses) != 4 * len(system.equations):
        raise ValueError("expected complete parity packets on distinct scopes")
    return system


def greedy_row_packing(equations):
    """Input equations are in the lexicographic scope order of the printed extractor."""
    occupied = 0
    packing = []
    for j, (mask, _) in enumerate(equations):
        if not (mask & occupied):
            packing.append(j)
            occupied |= mask
    return tuple(packing)


class PhaseGas:
    """Four translates with common activities and canonical rejection at most 2^(-8n)."""

    envelope = ENVELOPE

    def nearest(self, word):
        return min(self.centers, key=lambda center: (word ^ center).bit_count())

    def draw(self, eta, rng):
        weight = self.activity(eta)
        if eta == 0:
            return rng.choice(self.centers)
        while True:
            center = rng.choice(self.centers)
            components = perfect_gas(self.ports, weight, self.envelope, rng)
            word = center ^ set_mask(site for c in components for site in c)
            if self.nearest(word) == center:
                return word

    def partition_interval(self, eta, error):
        """An enclosure with upper/lower <= 1+error for the signed native sum."""
        if not 0 < error <= 1:
            raise ValueError("expected a relative error in (0,1]")
        if eta == 0 and self.baseline_weight(eta) == 0:
            return F(0), F(0)
        weight = self.activity(eta)
        n = len(self.ports)
        reject_bound = F(1, 1 << (8 * n))
        if error < 8 * reject_bound:
            total = sum(self.word_weight(eta, word) for word in range(1 << n))
            return total, total
        budget = 0
        while 16 * n * F(1, 1 << (26 + 14 * budget)) > error:
            budget += 1
        lower, upper = partition_bounds(self.ports, weight, budget)
        prefactor = 4 * self.baseline_weight(eta)
        return prefactor * (1 - reject_bound) * lower, prefactor * upper

    def preparation(self, eta, epsilon):
        """Rational gate inputs: native masses or conditional tables on remaining sites."""
        n = len(self.ports)
        cutoff, budget = preparation_budgets(n, epsilon)
        weight = self.activity(eta, cutoff)
        if epsilon < F(8, 1 << (4 * n)):
            return "native", tuple(self.word_weight(eta, x) for x in range(1 << n))

        def options(remaining):
            return component_options(self.ports, weight, remaining, cutoff, budget)

        return "components", options


class ColdPhases(PhaseGas):
    """Site indices are the positions in the sorted list of printed variables."""

    @classmethod
    def from_clauses(cls, clauses, *, packed_errors=False):
        system = printed_packets(clauses)
        erased = greedy_row_packing(system.equations) if packed_errors else ()
        return cls(len(system.variables), system.equations, erased_rows=erased)

    def __init__(self, n, equations, *, erased_rows=()):
        equations = tuple(equations)
        erased = frozenset(erased_rows)
        if any(j < 0 or j >= len(equations) for j in erased):
            raise ValueError("unknown erased row")
        solution = solve_rows((eq for j, eq in enumerate(equations) if j not in erased), n)
        if solution is None:
            raise ValueError("inconsistent signed parity packets")
        origin, directions = solution
        basis = [d for d in directions if d]
        if len(basis) != 2:
            raise ValueError("expected two independent class flips")
        self.gauges = (0, basis[0], basis[1], basis[0] ^ basis[1])
        if any(3 * g.bit_count() != 2 * n for g in self.gauges[1:]):
            raise ValueError("expected three equal class sizes")
        self.centers = tuple(sorted(origin ^ g for g in self.gauges))
        self.residual = sum(1 << j for j, (mask, value) in enumerate(equations)
                            if ((mask & origin).bit_count() % 2) != value)
        if any((g & mask).bit_count() % 2 for g in self.gauges for mask, _ in equations):
            raise ValueError("erasure changed the full homogeneous phase directions")
        neighbors = [set() for _ in range(n)]
        self.columns = [0] * n
        for row, (mask, _) in enumerate(equations):
            sites = []
            while mask:
                unit = mask & -mask
                sites.append(unit.bit_length() - 1)
                mask ^= unit
            for site in sites:
                self.columns[site] |= 1 << row
                neighbors[site].update(sites)
        self.ports = tuple(tuple(sorted(near - {site})) for site, near in enumerate(neighbors))
        if max(map(len, self.ports)) > 48:
            raise ValueError("expected at most 48 variable neighbors")
        residual_degree = max((col & self.residual).bit_count() for col in self.columns)
        self.soundness_numerator = 14 - 6 * residual_degree
        if self.soundness_numerator <= 0:
            raise ValueError("the residual has more than two incident errors at a site")

    def native_loss(self, word):
        relative = word ^ self.centers[0]
        syndrome = self.residual
        while relative:
            unit = relative & -relative
            syndrome ^= self.columns[unit.bit_length() - 1]
            relative ^= unit
        return syndrome.bit_count()

    def exponent(self, component):
        mask = set_mask(component)
        if any((mask ^ g).bit_count() < len(component) for g in self.gauges):
            return None
        syndrome = 0
        for site in component:
            syndrome ^= self.columns[site]
        loss = syndrome.bit_count() - 2 * (syndrome & self.residual).bit_count()
        if 3 * loss < self.soundness_numerator * len(component):
            raise ValueError("the input violates the promised defect bound")
        return loss

    def activity(self, eta, cutoff=None):
        if eta < 0 or F(eta) ** self.soundness_numerator > F(1, 1 << 84):
            raise ValueError("the clause weight exceeds the signed-activity envelope")
        if eta == 0 and self.residual:
            raise ValueError("the frustrated native partition vanishes at clause weight zero")

        def weight(component):
            if cutoff is not None and len(component) > cutoff:
                return F(0)
            exponent = self.exponent(component)
            return F(0) if exponent is None else F(eta) ** exponent

        return weight

    def baseline_weight(self, eta):
        return F(eta) ** self.residual.bit_count()

    def word_weight(self, eta, word):
        return F(eta) ** self.native_loss(word)


def preparation_budgets(n, epsilon):
    if not 0 < epsilon <= 1:
        raise ValueError("expected a trace distance in (0,1]")
    cutoff = 0
    while (1 << cutoff) * epsilon ** 2 < 256 * n:
        cutoff += 1
    budget = 0
    while 64 * n ** 2 > epsilon * (1 << (26 + 14 * budget)):
        budget += 1
    return min(n, cutoff), budget


def component_options(ports, weight, remaining, cutoff, budget):
    """Conditional masses with deterministic, reproducible rational approximations."""
    if not remaining:
        return ()
    root = min(remaining)
    partitions = {}

    def approximate_sum(graph):
        if graph not in partitions:
            value = F(1)
            suffix = graph
            for site in sorted(graph):
                value *= insertion_ratio(ports, weight, suffix, site, budget)
                suffix = suffix - {site}
            partitions[graph] = value
        return partitions[graph]

    skip = remaining - {root}
    options = [(frozenset(), skip, approximate_sum(skip))]
    for component, boundary in rooted_sets(ports, remaining, root, cutoff):
        activity = weight(component)
        if activity:
            rest = remaining - component - boundary
            options.append((component, rest, activity * approximate_sum(rest)))
    total = sum(mass for _, _, mass in options)
    return tuple((c, rest, mass / total) for c, rest, mass in
                 sorted(options, key=lambda entry: set_mask(entry[0])))


def components_of(word, ports):
    available = {v for v in range(len(ports)) if word & (1 << v)}
    result = []
    while available:
        pending = [available.pop()]
        component = set(pending)
        while pending:
            new = available.intersection(ports[pending.pop()])
            available.difference_update(new)
            component.update(new)
            pending.extend(new)
        result.append(frozenset(component))
    return tuple(result)


def soundness_constants():
    small = F(11, 4) ** 31 * F(29, 16) ** 19 * F(2, 25) ** 17
    assert small < F(9, 10) ** 2
    for alpha, power in ((F(2, 25), 75), (F(1, 2), 3)):
        bernoulli = F(7, 10) + F(3, 10) * (1 - 2 * alpha) ** 3
        exponent = F(14, 3) * alpha * power
        assert exponent.denominator == 1
        assert 2 ** power * F(5, 2) ** int(exponent) * bernoulli ** (8 * power) < 1


def printed_control():
    scopes = finite_scopes()
    syndromes = image_words(scopes, 15)
    planted = 0b101011001100101
    charge = syndromes[planted]
    clauses = clauses_for(scopes, charge)
    Random(203).shuffle(clauses)
    chart = ColdPhases.from_clauses(clauses)
    accepted = Counter()
    available = ties = 0
    min_ratio = None
    classified = []
    for mask, syndrome in enumerate(syndromes):
        parts = components_of(mask, chart.ports)
        exponents = [chart.exponent(c) for c in parts]
        loss = syndrome.bit_count()
        distance = min((mask ^ g).bit_count() for g in chart.gauges)
        if distance:
            ratio = F(loss, distance)
            min_ratio = ratio if min_ratio is None else min(ratio, min_ratio)
            assert 3 * loss >= 14 * distance
        if None not in exponents:
            assert sum(exponents) == loss
            classified.append((mask, loss))
    for center in chart.centers:
        for mask, exponent in classified:
            word = center ^ mask
            assert (syndromes[word] ^ charge).bit_count() == exponent
            available += 1
            if chart.nearest(word) == center:
                accepted[word] += 1
                ties += sum((word ^ c).bit_count() == mask.bit_count() for c in chart.centers) > 1
    assert len(accepted) == 1 << 15 and set(accepted.values()) == {1}
    assert available > len(accepted) and ties > 0
    try:
        ColdPhases.from_clauses(clauses_for(scopes, 0x5c14312c5cabfc07eb76709163cc97))
    except ValueError as exc:
        assert "inconsistent" in str(exc)
    else:
        raise AssertionError("accepted the far signing")
    return len(accepted), available, ties, min_ratio


def prefix_control():
    scopes = tuple(product((1, 2), (3, 4), (5, 6))) * 6
    n = 6
    syndromes = image_words(scopes, n)
    charge = syndromes[25]
    equations = tuple((set_mask(v - 1 for v in row), (charge >> j) & 1) for j, row in enumerate(scopes))
    chart = ColdPhases(n, equations)
    paths = atoms = intervals = draws = 0
    for eta in (F(0), F(1, 64), F(1, 1 << 256)):
        target = [eta ** ((s ^ charge).bit_count()) for s in syndromes]
        target_total = sum(target)
        target = [p / target_total for p in target]
        for epsilon in (F(1, 16), F(1, 1 << 50)):
            lo, hi = chart.partition_interval(eta, epsilon)
            assert lo <= target_total <= hi and hi <= (1 + epsilon) * lo
            intervals += 1
        mode, masses = chart.preparation(eta, F(1, 1 << 26))
        assert mode == "native" and [p / sum(masses) for p in masses] == target
        epsilon = F(1, 128)
        mode, options = chart.preparation(eta, epsilon)
        assert mode == "components"
        raw = {}
        stack = [(frozenset(range(n)), 0, F(1))]
        while stack:
            remaining, mask, mass = stack.pop()
            if not remaining:
                assert mask not in raw
                raw[mask] = mass
                paths += 1
            else:
                for component, rest, prob in options(remaining):
                    stack.append((rest, mask | set_mask(component), mass * prob))
        assert sum(raw.values()) == 1
        proposal = [F(0)] * (1 << n)
        for center in chart.centers:
            for mask, mass in raw.items():
                word = center ^ mask
                if chart.nearest(word) == center:
                    proposal[word] += mass / 4
        canonical_mass = sum(proposal)
        assert canonical_mass >= 1 - F(1, 1 << (8 * n)) - F(1, 128)
        for q, p in zip(proposal, target):
            assert (1 - F(1, 256)) * p <= q / canonical_mass <= (1 + F(1, 256)) * p
            # The zero-label subspace has amplitude sqrt(q) at this word.
            assert q >= (1 - epsilon ** 2 / 16) * p
            atoms += 1
        rng = Random(17)
        for _ in range(32):
            assert target[chart.draw(eta, rng)] > 0
            draws += 1
    return paths, atoms, intervals, draws


if __name__ == "__main__":
    soundness_constants()
    words, proposals, ties, soundness = printed_control()
    print(f"{words} native words, {proposals} compatible chart words, {ties} assigned ties, minimum loss/distance {soundness}")
    paths, atoms, intervals, draws = prefix_control()
    print(f"{paths} unique component histories, {atoms} accepted amplitude probabilities, {intervals} count enclosures, {draws} exact sampler calls")
