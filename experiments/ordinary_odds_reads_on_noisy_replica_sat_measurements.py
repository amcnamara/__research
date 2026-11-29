"""Read one noisy label using up to five ordinary-strength settings on the same physical meter."""

from fractions import Fraction as F

from rounding_noisy_conditionals_on_cold_sat_row_bases import ERROR


LAST = F(524643,134217728)
COPIES = 24


def odds_read(history, scope, reader, *, weight=LAST, error=ERROR):
    """Reader returns the canonical parity-one probability at a multiplier weight**(-j) on its odds."""
    if not 0 < weight < 1 or not 0 <= error <= ERROR:
        raise ValueError("expected an ordinary cold factor and a calibrated probability error")
    tau = weight**COPIES/(1+weight**COPIES)
    def ask(j):
        value = F(reader(history,scope,j))
        if not 0 <= value <= 1:
            raise ValueError("each received probability must lie in the unit interval")
        return value
    center = ask(0)
    if F(1,25) <= center <= F(24,25):
        return tau+(1-2*tau)*center, (0,), "direct"
    reports = {0:center, 2:ask(2)}
    if reports[2] < F(1,2):
        return F(0), tuple(reports), "endpoint"
    reports[-2] = ask(-2)
    if reports[-2] > F(1,2):
        return F(1), tuple(reports), "endpoint"
    for j in (-1,1):
        reports[j] = ask(j)
    best = max(reports,key=lambda j:min(reports[j],1-reports[j]))
    p = reports[best]
    # Undo the tilt without taking a floating logarithm. Accurate inputs let the chosen
    # report stay strictly between zero and one, even when the base law has hard zeros.
    base = p/(p+(1-p)*weight**(-best))
    return tau+(1-2*tau)*base, tuple(reports), "tilted"


def tilted_probability(p,t):
    return t*p/(1-p+t*p)
