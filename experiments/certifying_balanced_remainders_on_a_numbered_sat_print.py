"""Verify a rational all-edge dual directly on either numbered SAT printer."""

from dataclasses import dataclass
from fractions import Fraction

from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from rounding_hit_rows_after_a_numbered_sat_feedback_deletion import expected_minimum
from source_ground_certificates import is_psd


@dataclass(frozen=True)
class KeptRowCertificate:
    kept_fraction_upper: Fraction
    joint_price_per_pivot_lower: Fraction
    excludes_initial_passing_certificate: bool


def verify_numbered_dual(printed, diagonal):
    """The diagonal is normalized to the fraction of ordinary rows and keyed by raw site."""
    source, _ = record_from_native(printed)
    sites = sorted({abs(v) for _, a, b in source.rows for v in (a, b)})
    if set(diagonal) != set(sites):
        raise ValueError("the dual must specify every exterior site")
    if any(type(value) not in (int, Fraction) for value in diagonal.values()):
        raise ValueError("expected an exact rational dual")
    positions = {v: i for i, v in enumerate(sites)}
    scale = 2*len(source.rows)
    matrix = [[0]*len(sites) for _ in sites]
    for v, i in positions.items():
        matrix[i][i] = scale*diagonal[v]
    for _, a, b in source.rows:
        i, j = positions[abs(a)], positions[abs(b)]
        sign = 1 if (a < 0) == (b < 0) else -1
        matrix[i][j] += sign
        matrix[j][i] += sign
    if not is_psd(matrix):
        raise ValueError("the rational signed matrix fails positive semidefiniteness")
    upper = min(Fraction(1), sum(map(Fraction, diagonal.values())))
    lower = expected_minimum(0, 15, 0, 15)*max(0, 1-2*upper)
    return KeptRowCertificate(upper, lower, lower >= Fraction(45, 8))
