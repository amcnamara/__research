"""Cold partition estimates for planar retained clauses with shared private state sites."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from counted_boundaries_on_a_private_clause_cycle import loss
from planar_cold_clause_partition import characters
from planar_face_spin_weights import planar_spin_mass, spin_values


@dataclass
class JunctionEstimate:
    """The true log2 partition lies within error_bits of log2(center)."""

    center: Fraction
    error_bits: Fraction
    fit_error_bits: Fraction
    entropy_bits: Fraction
    rounding_error_bits: Fraction
    constant_bits: int
    edge_bits: dict
    clause_count: int
    word_size: int

    def cold_decision(self):
        """Decide the promised zero versus at least m/16 failed rows."""
        m = self.clause_count
        if m == 0 or self.word_size > 3*m or self.error_bits > 6*m:
            raise ValueError("the certificate exceeds the native decision budget")
        return self.center**2 > Fraction(1, 1 << (13*m))


def _proper(rows):
    return all(len(row) == 3 and all(type(v) is int and v != 0 for v in row)
               and len({abs(v) for v in row}) == 3 for row in rows)


def _packet_preferences(packet):
    """Recognize the two endpoint costs and single private penalty on the literal table."""
    if len(packet.edge) != 2 or len(packet.helpers) != 1 or len(packet.rows) not in (5, 13):
        raise ValueError("expected a five- or thirteen-row packet with one private helper")
    names = (*packet.edge, packet.left, packet.right, *packet.helpers)
    if (len(set(names)) != 5 or any(type(v) is not int or v <= 0 for v in names)
            or not _proper(packet.rows)
            or any(abs(lit) not in names for row in packet.rows for lit in row)):
        raise ValueError("the packet must use five distinct named sites and proper local rows")
    offsets = int(len(packet.rows) == 13)
    words = tuple(product((0, 1), repeat=5))
    losses = [loss(packet.rows, dict(zip(names, bits))) for bits in words]
    for wanted_left, wanted_right in product((0, 1), repeat=2):
        residual = []
        for (u, v, left, right, helper), value in zip(words, losses):
            base = (offsets+(u ^ v))*((left != wanted_left)+(right != wanted_right))
            if value != base:
                residual.append(((left, right, helper), value-base))
        # The one forbidden private triple occurs once for each of the four core words.
        if len(residual) == 4 and len(set(residual)) == 1 and residual[0][1] == 1:
            return offsets, wanted_left, wanted_right
    raise ValueError("literal losses do not have the registered endpoint and helper form")


def _site_fit(incidences):
    """Return affine minimax secant coefficients and a uniform additive energy error."""
    # With h fixed, an incident packet contributes (offset + b) for a wrong sign.
    # E0 - E1 = baseline + sum(sign * b). Each threshold interval is exact
    # on the independent difference cube, which also encloses feasible words.
    baseline = sum(sign*offset for _, offset, sign in incidences)
    low = baseline - sum(sign < 0 for _, _, sign in incidences)
    high = baseline + sum(sign > 0 for _, _, sign in incidences)
    if low >= 0:
        slope, intercept, error = 1, 0, Fraction(0)
    elif high <= 0:
        slope, intercept, error = -1, 0, Fraction(0)
    else:
        slope = Fraction(high+low, high-low)
        gap = Fraction(-2*high*low, high-low)
        intercept = gap / 2
        error = gap / 4
    constant = Fraction(sum(offset for _, offset, _ in incidences)-slope*baseline-intercept, 2)
    coeffs = {edge: Fraction(1-slope*sign, 2) for edge, _, sign in incidences}
    return constant, coeffs, error


def junction_estimate(core_rows, packets, core_variables=None):
    """Estimate full Z at t=2^-256 from actual CyclePacket records and proper core rows.

    The private states may form any multigraph with distinct endpoints per packet.
    Retained marks are distinct unordered pairs on the planar core (including marks
    of zero initial coupling). Declared core_variables may include free retained bits.
    The rounded private multiplier at a core word has log2 equal to constant_bits
    plus the sum of edge_bits times the corresponding edge differences.
    """
    core_rows = tuple(tuple(row) for row in core_rows)
    packets = tuple(packets)
    if not _proper(core_rows):
        raise ValueError("the core requires proper ternary rows")
    preferences = [_packet_preferences(p) for p in packets]
    marks = [tuple(sorted(p.edge)) for p in packets]
    if len(set(marks)) != len(marks):
        raise ValueError("each packet must mark a distinct retained edge")
    marked_names = {v for e in marks for v in e}
    if core_variables is None:
        core_variables = marked_names | {abs(v) for row in core_rows for v in row}
    variables, terms = characters(core_rows, core_variables)
    if not marked_names <= set(variables):
        raise ValueError("the declared retained sites must cover the marked endpoints")
    if any(len(scope) > 2 and w for scope, w in terms.items()):
        raise ValueError("the retained core has a nonzero higher-order character")
    states = {v for p in packets for v in (p.left, p.right)}
    helpers = {p.helpers[0] for p in packets}
    if (len(helpers) != len(packets) or helpers & states
            or (states | helpers).intersection(variables)):
        raise ValueError("each helper is private to one packet, disjoint from states and core")

    incidence = defaultdict(list)
    for p, edge, (offset, a, c) in zip(packets, marks, preferences):
        incidence[p.left].append((edge, offset, 2*a-1))
        incidence[p.right].append((edge, offset, 2*c-1))
    # At least one filling attains minimum loss: for every packet one helper value
    # avoids its only private penalty. At most 2^(#states+#helpers) fillings exist.
    entropy = Fraction(len(states)+len(helpers), 2)
    real_constant = entropy
    fit_bits = Fraction(0)
    real_coeffs = Counter()
    for group in incidence.values():
        const, coeffs, err = _site_fit(group)
        real_constant -= 256*const
        fit_bits += 256*err
        for e, value in coeffs.items():
            real_coeffs[e] -= 256*value
    constant_bits = round(real_constant)
    edge_bits = {edge: round(value) for edge, value in real_coeffs.items()}
    rounding = abs(constant_bits-real_constant) + sum(
        abs(edge_bits[e]-v) for e, v in real_coeffs.items())

    # Eight times the core loss has Walsh coefficients w. Thus a pair contributes
    # log2 weights -32*w and +32*w on agreement and disagreement, respectively.
    scalar = Fraction(2)**(constant_bits-32*terms.get((), 0))
    core_weights = {((0, scope[0]) if len(scope) == 1 else scope): w
                    for scope, w in terms.items() if scope and w}
    has_anchor = any(0 in edge for edge in core_weights)
    factors = []
    for edge in sorted(core_weights.keys() | edge_bits.keys()):
        w = 32*core_weights.get(edge, 0)
        pair = Fraction(2)**(-w), Fraction(2)**(w+edge_bits.get(edge, 0))
        factors.append((edge, spin_values(pair, 2)))
    spin_names = ((0,) if has_anchor else ()) + tuple(variables)
    center = scalar*planar_spin_mass(spin_names, factors)/(2 if has_anchor else 1)
    return JunctionEstimate(center, fit_bits+entropy+rounding, fit_bits, entropy, rounding,
                            constant_bits, edge_bits, len(core_rows)+sum(len(p.rows) for p in packets),
                            len(variables)+len(states)+len(helpers))
