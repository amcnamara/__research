"""Bound the full robust row mean using the loss range on an old-variable subcube."""

from dataclasses import dataclass
from fractions import Fraction

from planar_old_scopes_for_the_robust_row_mean import grouped_tables
from positive_wire_contraction_for_the_robust_row_mean import recover_source


@dataclass(frozen=True)
class MeanInterval:
    lower: Fraction
    upper: Fraction
    old_lower: int
    subcube_upper: int
    pin: tuple | None

    @property
    def midpoint(self):
        return (self.lower + self.upper) / 2

    @property
    def radius(self):
        return (self.upper - self.lower) / 2


def pressure_endpoints(clause_count, gates, rows, lower, reference_loss, fixed):
    """Physical interval from a proved lower loss and a reference normalization bound."""
    if not (0 <= lower <= reference_loss <= clause_count and fixed >= 0):
        raise ValueError("invalid original loss or reference cost")
    denominator = 747*(1 << 20)
    numerator = (denominator*(4*gates + 2*reference_loss)
                 + (3*fixed + 7*lower + 18*(reference_loss-lower))*(1 << 20) + clause_count)
    return (Fraction(4*gates+2*lower, rows),
            Fraction(numerator, denominator*rows) + Fraction(rows-16*gates, (1 << 125)*rows))


def subcube_interval(clauses, gates, rows):
    """Try the full cube and every single old-variable pin at both native activities."""
    if not clauses or gates < 2*len(clauses) or rows < 16*gates:
        raise ValueError("expected a nonempty robust print and its gate and row counts")
    factors, lower = grouped_tables(clauses)
    whole_upper = lower
    reductions = {}
    for table in factors.values():
        top = max(table.costs.values())
        whole_upper += top
        for j, site in enumerate(table.sites):
            for bit in (0, 1):
                pinned = max(cost for word, cost in table.costs.items() if word[j] == bit)
                key = site, bit
                reductions[key] = reductions.get(key, 0) + top - pinned
    candidates = [(whole_upper, None)]
    candidates.extend((whole_upper - saved, pin) for pin, saved in reductions.items())
    best = None
    for upper, pin in candidates:
        lo, hi = pressure_endpoints(len(clauses), gates, rows, lower, upper, int(pin is not None))
        if best is None or hi < best.upper:
            best = MeanInterval(lo, hi, lower, upper, pin)
    return best


def numbered_interval(parities):
    """Read the signed physical parity rows and price the recovered original source."""
    clauses, gates, rows = recover_source(parities)
    return subcube_interval(clauses, gates, rows)
