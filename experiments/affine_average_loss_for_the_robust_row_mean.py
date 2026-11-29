"""Certify the physical row mean from the average signed loss of an affine restriction."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from affine_selector_fourier_groups import affine_space
from parity_directions_for_weighted_native_loss import insert
from planar_old_scopes_for_the_robust_row_mean import grouped_tables
from positive_wire_contraction_for_the_robust_row_mean import recover_source
from residual_loss_after_xor_extraction import extract_packets, walsh_eighths
from subcube_loss_bounds_for_the_robust_row_mean import pressure_endpoints


@dataclass
class AffineMean:
    lower: Fraction
    upper: Fraction
    old_lower: int
    expected_loss: Fraction
    rank: int
    word: dict
    scored_loss: int

    @property
    def radius(self):
        return (self.upper-self.lower)/2

    @property
    def midpoint(self):
        return (self.upper+self.lower)/2


def evaluate(clauses, gates, rows, variables, equations, lower):
    solution = affine_space(len(variables), equations)
    if solution is None:
        raise ValueError("the prescribed parity restrictions have no common word")
    dimension, coordinates = solution
    forms = dict(zip(variables, coordinates, strict=True))
    coefficients = walsh_eighths(clauses, forms)
    mean = Fraction(coefficients.get(0, 0), 8)

    # On fixing the highest free coordinate of a character, its value is settled.
    # Every term with a higher unassigned coordinate still has mean zero.
    ending = defaultdict(list)
    for mask, value in coefficients.items():
        if mask:
            ending[mask.bit_length()-1].append((mask, value))
    parameters = 0
    for bit in sorted(ending):
        gain = sum(value*(-1 if (parameters & mask).bit_count() % 2 else 1)
                   for mask, value in ending[bit])
        if gain > 0:
            parameters |= 1 << bit
    word = {site: (form & 1) ^ ((parameters & (form >> 1)).bit_count() % 2)
            for site, form in forms.items()}
    score = sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in clauses)
    if not lower <= score <= mean:
        raise ArithmeticError("the returned original word failed its two loss bounds")
    rank = len(variables)-dimension
    lo, hi = pressure_endpoints(len(clauses), gates, rows, lower, mean, rank)
    return AffineMean(lo, hi, lower, mean, rank, word, score)


def old_input(clauses, gates, rows):
    source = tuple(tuple(row) for row in clauses)
    if not source or gates < 2*len(source) or rows < 16*gates:
        raise ValueError("expected a nonempty original source with its robust print sizes")
    _, lower = grouped_tables(source)
    return source, lower


def prescribed_affine_mean(clauses, gates, rows, restrictions):
    """Each restriction gives a sequence of original site names and their required XOR."""
    source, lower = old_input(clauses, gates, rows)
    variables = tuple(sorted({abs(v) for row in source for v in row}))
    indices = {v: j for j, v in enumerate(variables)}
    equations = []
    for sites, rhs in restrictions:
        if rhs not in (0, 1):
            raise ValueError("expected a binary right hand side")
        mask = 0
        for v in sites:
            if v not in indices:
                raise ValueError("parity restriction uses an absent original site")
            mask ^= 1 << indices[v]
        equations.append((mask, rhs))
    return evaluate(source, gates, rows, variables, equations, lower)


def automatic_affine_mean(clauses, gates, rows):
    """Try both signs at the most frequent site with nearby consistent printed packets."""
    source, lower = old_input(clauses, gates, rows)
    system = extract_packets(source)
    counts = Counter(abs(v) for row in source for v in row)
    center = min(counts, key=lambda v: (-counts[v], v))
    indices = {v: j for j, v in enumerate(system.variables)}
    center_mask = 1 << indices[center]
    incident_pairs = set()
    for row in source:
        sites = {abs(v) for v in row}
        if center in sites:
            incident_pairs.add(sum(1 << indices[v] for v in sites if v != center))
    rhs_count = Counter(mask for mask, _ in system.equations)
    nearby = []
    for mask, rhs in system.equations:
        if rhs_count[mask] != 1:
            continue
        bits = []
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            bits.append(bit)
            remaining ^= bit
        if mask & center_mask or any((a | b) in incident_pairs for a, b in combinations(bits, 2)):
            nearby.append((mask, rhs))

    best = evaluate(source, gates, rows, system.variables, (), lower)
    for value in (0, 1):
        basis = {indices[center]: (center_mask, value)}
        for mask, rhs in nearby:
            insert(mask, rhs, basis)
        candidate = evaluate(source, gates, rows, system.variables, tuple(basis.values()), lower)
        if candidate.upper < best.upper:
            best = candidate
    return best


def numbered_affine_mean(parities):
    """Recover the signed original source from its actual numbered physical parity rows."""
    return automatic_affine_mean(*recover_source(parities))
