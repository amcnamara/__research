"""Replay the finite gate profiles, the subcube bound and the connected sources with an arbitrary residual."""

import argparse
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_large_signed_classes_on_ordinary_gap_and_row_inputs import native_counts
from check_lean_dyadic_thermal_mean import crossing_histogram, upper_power
from check_lean_intact_gate_partition import INTACT
from check_lean_positive_syndrome_partition import POSITIVE
from check_lean_robust_decoder import MODULES
from native_reprint_of_robust_matching_losses import native_parity_weights, raw_parity_rows
from positive_wire_contraction_for_the_robust_row_mean import clause_flags, gate_factors, row_estimate
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from subcube_loss_bounds_for_the_robust_row_mean import numbered_interval, subcube_interval


def local_profiles():
    count = 0
    for q in (F(1, 8), F(1, 1024), F(1, 2**502)):
        for signs in product((-1, 1), repeat=3):
            clause = tuple(i*s for i, s in enumerate(signs, 1))
            for bits in product((0, 1), repeat=3):
                counts = clause_flags(clause, dict(zip((1, 2, 3), bits)))
                best = next(i for i, n in enumerate(counts) if n)
                gates = 2 + sum(v > 0 for v in clause)
                assert sum(counts) <= 16 and counts[best] <= gates**best
                weight = sum(n*q**i for i, n in enumerate(counts))
                tilt = sum(n*(4*q)**i for i, n in enumerate(counts))
                assert q**best <= weight <= q**best * gates**best * (1+32*q)
                assert tilt <= 4**best * (1+32768*q) * weight
                count += 1
    for decorated in (False, True):
        good, bad = native_parity_weights(decorated)
        z = bad/good
        e, b = gate_factors(z)
        next_e, next_b = gate_factors(2*z)
        assert F(1, 2**504) < b/e < F(1, 2**502)
        assert next_e/e < 1+F(1, 2**480) and next_b/(4*b) < 1+F(1, 2**480)
    assert 5*4**249 < 2**502 and 5**3 < 2**7 and 4485*497 < 2**479
    return count


def power_controls():
    checks = 0
    for weights in product(range(3), repeat=3):
        for ys in product((0, 1, 2, 4), repeat=3):
            z = sum(weights)
            first = sum(w*y for w, y in zip(weights, ys))
            for k in (1, 2, 3, 8, 249):
                assert first**k <= z**(k-1)*sum(w*y**k for w, y in zip(weights, ys))
                checks += 1
    return checks


def stripped_polynomial(hist, z, precision=640):
    """Outward Horner enclosure after removing the least monomial; both endpoints scaled equally."""
    scale = 1 << precision
    low = high = 0
    for degree in range(max(hist), min(hist)-1, -1):
        low = hist[degree]*scale + low*z.numerator//z.denominator
        high = hist[degree]*scale - (-(high*z.numerator)//z.denominator)
    return low, high


def direct_gate_sums():
    corners = [tuple(i*s for i, s in enumerate(signs, 1)) for signs in product((-1, 1), repeat=3)]
    fixtures = [[row] for row in corners] + [corners, corners + [corners[0]], corners + corners]
    checks = 0
    for clauses in fixtures:
        hist = crossing_histogram(clauses)
        gates, _ = native_counts(clauses)
        v = min(sum(all((bits[abs(t)-1] == (t < 0)) for t in row) for row in clauses)
                for bits in product((0, 1), repeat=3))
        assert min(hist) == 4*gates+2*v
        for decorated in (False, True):
            good, bad = native_parity_weights(decorated)
            z = bad/good
            lo, _ = stripped_polynomial(hist, z)
            _, hi = stripped_polynomial(hist, 2*z)
            assert upper_power(F(hi, lo), 1491) <= 6*len(clauses)+8*v
            checks += 1
    return checks


def pinned_old_words():
    corners = [tuple(i*s for i, s in enumerate(signs, 1)) for signs in product((-1, 1), repeat=3)]
    comparisons = 0
    for clauses in ([row] for row in corners):
        comparisons += check_all_completions(clauses)
    for shift in range(8):
        rows = [corners[shift], corners[(shift+1) % 8], (4, -5, 1), (-1, 2, -5)]
        comparisons += check_all_completions(rows)
    return comparisons


def check_all_completions(clauses):
    names = sorted({abs(v) for row in clauses for v in row})
    words = [dict(zip(names, bits)) for bits in product((0, 1), repeat=len(names))]
    checked = 0
    for word in words:
        true_sites = [[abs(v) for v in row if word[abs(v)] ^ (v < 0)] for row in clauses]
        loss = sum(not sites for sites in true_sites)
        pins = {sites[0] for sites in true_sites if sites}
        assert len(pins) <= len(clauses)-loss
        extensions = 0
        for other in words:
            if all(word[k] == other[k] for k in pins):
                other_loss = sum(not any(other[abs(v)] ^ (v < 0) for v in row) for row in clauses)
                assert other_loss <= loss
                extensions += 1
        assert extensions == 2**(len(names)-len(pins))
        checked += extensions
    return checked


def padded(residual, far):
    names = sorted({abs(v) for row in residual for v in row})
    switch, second, last = range(max(names)+1, max(names)+4)
    scopes = [(switch, second, site) for site in names]
    scopes += [(switch, second, last)]*(64*len(residual)-len(scopes))
    rows = list(residual)
    for a, b, c in scopes:
        if far:
            rows.extend((a*x, b*y, c*z) for x, y, z in product((-1, 1), repeat=3))
        else:
            rows.extend([(-a, -b, -c)]*8)
    return rows


def padded_controls():
    samples = []
    for r in (1, 8, 32, 128):
        # Distinct residual scopes ensure the same elementary bracket is genuinely [l, l+r].
        residual = [(i, -(i+1), i+2) for i in range(1, r+1)]
        for far in (False, True):
            rows = padded(residual, far)
            g, s = native_counts(rows)
            interval = subcube_interval(rows, g, s)
            lower, upper = 64*r*int(far), 64*r*int(far)+r
            # An extra pin on a residual name may improve the returned upper endpoint.
            assert interval.old_lower >= lower and interval.subcube_upper <= upper
            assert interval.radius < F(1, 2**22)
            same_bracket = (r + F(int(not far) + F(7*lower, 3) + 6*r, 498)
                            + F(len(rows), 1494*(1 << 20)))/s + F(s-16*g, (1 << 126)*s)
            assert interval.radius <= same_bracket < F(1, 2**22)
            old_mid, old_error = row_estimate(len(rows), g, s, upper)
            old_radius = (old_mid+old_error-F(4*g+2*lower, s))/2
            assert old_radius > F(1, 2**22)
            samples.append((r, far, s, float(old_radius), float(interval.radius)))
    for source in ([(-1,-2,-3)], [(1,-2,3)]):
        lift = RobustMatchingLift(source, 13)
        g, s = native_counts(source)
        assert s == 4*len(lift.base) and g == len(lift.gates)
        assert numbered_interval(raw_parity_rows(lift)) == subcube_interval(source, g, s)
    return samples


def formal(executable):
    directory = Path(__file__).resolve().parents[1] / "lean"
    version = subprocess.check_output([executable, "--version"], cwd=directory, text=True)
    assert "4.19.0" in version and "6caaee842e94" in version
    command = [executable, "-t", "0", "-s", "131072", "--root=."]
    new_modules = ("DyadicThermalMean", "FiniteRootOverhead", "RobustThermalSecant", "FiniteIntegerPowerMean",
                   "RobustOldThermalTables", "RobustOldSubcube", "OldLossMomentTransfer")
    declarations = ("RobustLift.Dyadic.integer_young", "RobustLift.Dyadic.power_mean",
                    "RobustLift.Positive.private_profile", "RobustLift.Positive.literal_private_loss",
                    "RobustLift.Positive.Native.flag_odds", "RobustLift.Positive.Native.gate_tilt",
                    "RobustLift.Positive.witness_budget", "RobustLift.Positive.distinct_pin_budget",
                    "RobustLift.Positive.protect_old_loss", "RobustLift.Positive.old_subcube_words",
                    "RobustLift.Positive.collect_old_moment", "RobustLift.Positive.calibrate_1491",
                    "RobustLift.Positive.registered_midpoint", "RobustLift.Positive.numbered_mean_of_original_budget")
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        for name in (*MODULES, *POSITIVE, *INTACT, *new_modules):
            subprocess.run([*command, "-o", str(Path(temp)/(name+".olean")), name+".lean"],
                           cwd=directory, env=env, check=True)
        source = "import RobustOldSubcube\nimport OldLossMomentTransfer\n"
        source += "".join(f"#print axioms {name}\n" for name in declarations)
        report = subprocess.check_output([*command, "--stdin"], cwd=directory, env=env, input=source, text=True)
        print(report.rstrip())
        for name in declarations:
            line = next(line for line in report.splitlines() if line.startswith(f"'{name}'"))
            if "does not depend on any axioms" not in line:
                found = re.search(r"depends on axioms:\s*\[([^]]*)\]", line)
                assert found and set(found[1].split(", ")) <= {"propext", "Quot.sound"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    formal(args.lean)
    print("Clause tilts, finite power means, native pressure intervals:", local_profiles(), power_controls(), direct_gate_sums())
    print("Original words respecting their fixed literals:", pinned_old_words())
    print("Residual clauses, far sign, parity rows, previous and subcube radii:", padded_controls())
