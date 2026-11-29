"""Replay the finite dyadic mean certificate on exact weighted spectra and the pinned Lean kernel."""

import argparse
import os
import re
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path

from check_lean_intact_gate_partition import INTACT
from check_lean_positive_syndrome_partition import POSITIVE
from check_lean_robust_decoder import MODULES
from native_reprint_of_robust_matching_losses import native_parity_weights
from parity_scores_at_five_row_junctions import thermal_table
from positive_wire_contraction_for_the_robust_row_mean import clause_flags
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_pair_summaries_on_affine_sat import clauses_for


def exact_means():
    passed = equal = 0
    for weights in product(range(4), repeat=4):
        mass = sum(weights)
        numerator = sum(loss * weight for loss, weight in enumerate(weights))
        tilted = sum(2**loss * weight for loss, weight in enumerate(weights))
        for denominator in range(1, 7):
            for budget in range(3 * denominator + 1):
                if tilted**denominator <= 2**budget * mass**denominator:
                    assert denominator * numerator <= budget * mass
                    passed += 1
                    equal += denominator * numerator == budget * mass
    assert (passed, equal) == (7257, 141)
    return passed, equal


def native_moments():
    """Enumerate every raw word of two finite quartet lists and sum their literal private weights."""
    records = 0
    for scopes, charges in (
        (((1, 2, 3), (2, 3, 4), (1, 3, 4)), 0b101),
        (((1, 2, 3), (1, 2, 3), (2, 3, 4), (1, 4, 5)), 0b0110),
    ):
        clauses = clauses_for(scopes, charges)
        for decorated in (False, True):
            local = thermal_table(decorated)
            good, bad = native_parity_weights(decorated)
            rho = bad / good
            mass = weighted_loss = tilted = Fraction(0)
            for bits in product((0, 1), repeat=max(map(max, scopes))):
                errors = sum((sum(bits[i-1] for i in row) ^ (charges >> j)) & 1
                             for j, row in enumerate(scopes))
                literal = prod(local[sum(bits[abs(v)-1] ^ (v < 0) for v in row)] for row in clauses)
                literal /= good**len(scopes)
                assert literal == rho**errors
                mass += literal
                weighted_loss += errors * literal
                tilted += (2*rho)**errors
                records += 1
            for d in (1, 3, 7, 16):
                p = upper_power(tilted / mass, d)
                assert d*weighted_loss <= p*mass
    return records


def upper_power(ratio, denominator):
    """An integer upper bound on denominator times log2(ratio), rounded outward."""
    scale = 1 << 64
    top = -(-(ratio.numerator * scale) // ratio.denominator)
    return (top**denominator - 1).bit_length() - 64*denominator


def crossing_histogram(clauses):
    """Count complete centered wire and high-bit settings by total crossing loss."""
    names = sorted({abs(v) for row in clauses for v in row})
    gates = sum(2 + sum(v > 0 for v in row) for row in clauses)
    wrong = Counter()
    for bits in product((0, 1), repeat=len(names)):
        word = dict(zip(names, bits))
        counts = Counter({0: 1})
        for row in clauses:
            local = {i: m for i, m in enumerate(clause_flags(row, word)) if m}
            counts = convolve(counts, local)
        wrong.update(counts)
    energies = Counter()
    for fails, pop in wrong.items():
        hist = Counter({0: pop})
        for _ in range(gates-fails):
            hist = convolve(hist, {4: 8, 8: 48, 12: 8})
        for _ in range(fails):
            hist = convolve(hist, {6: 32, 10: 32})
        energies.update(hist)
    return energies


def convolve(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] += a*b
    return result


def numbered_gate_certificates():
    """Compare a signed-input secant with the attained minimum on both full printers."""
    fixtures = [[(-1, -2, -3)], [(1, 2, 3)],
                [tuple(s * i for i, s in enumerate(signs, 1)) for signs in product((-1, 1), repeat=3)]]
    passed = 0
    for clauses, old_min in zip(fixtures, (0, 0, 1), strict=True):
        lift = RobustMatchingLift(clauses, hub_side=13)
        rows = 4*len(lift.base)
        clean = rows-16*len(lift.gates)
        hist = crossing_histogram(clauses)
        h = min(hist)
        assert h == 4*len(lift.gates)+2*old_min
        for decorated in (False, True):
            good, bad = native_parity_weights(decorated)
            z = bad / good
            # On dividing the two polynomials by their least monomials, every
            # nonconstant numerator monomial is at most 2z and the denominator is at least hist[h].
            upper = 2**h * (1 + 2*z * Fraction(hist.total()-hist[h], hist[h]))
            denominator = 512
            p = upper_power(upper, denominator)
            assert p == denominator*h+1
            width = (Fraction(p, denominator)-h+Fraction(clean, 1 << 125))/rows
            assert 0 < width < Fraction(1, 1 << 22)
            passed += 1
    return passed


def root_controls():
    assert 800**32 < 2*783**32
    assert 400**16 > 2*383**16
    for decorated in (False, True):
        good, bad = native_parity_weights(decorated)
        assert 2*bad*(25*2**125)**2 < good*17**2
        assert good < 2*bad*(2**126)**2
    checks = 0
    for size in range(1, 17):
        for numerator in range(1, size+1):
            for group in range(1, 9):
                # Check the universal finite geometric estimate at every legal mass.
                v = size*group
                for n in range(group+1):
                    assert (v+numerator)**n*(v-n*numerator) <= v**(n+1)
                    checks += 1
    return checks


def verify(executable):
    directory = Path(__file__).resolve().parents[1] / "lean"
    command = [executable, "-t", "0", "-s", "131072", "--root=."]
    version = subprocess.check_output([executable, "--version"], cwd=directory, text=True)
    assert "4.19.0" in version and "6caaee842e94" in version
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        for name in (*MODULES, *POSITIVE, *INTACT, "DyadicThermalMean", "FiniteRootOverhead", "RobustThermalSecant"):
            subprocess.run([*command, "-o", str(Path(temp) / (name + ".olean")), name + ".lean"],
                           cwd=directory, env=env, check=True)
        declarations = ["RobustLift.Dyadic.tangent", "RobustLift.Dyadic.mean_of_ratio"]
        declarations += ["RobustLift.Positive.Native." + name for name in
                         ("grouped_root_bound", "doubled_root", "root_envelope", "next_envelope_fails",
                          "ratio_transfer", "tilt_identity", "raw_mean_of_clean_ratio", "numbered_mean_of_gate_ratio")]
        source = "import RobustThermalSecant\n" + "".join(f"#print axioms {name}\n" for name in declarations)
        report = subprocess.check_output([*command, "--stdin"], cwd=directory, env=env, input=source, text=True)
        for name in declarations:
            line = next(row for row in report.splitlines() if row.startswith(f"'{name}'"))
            if "does not depend on any axioms" not in line:
                axioms = re.search(r"depends on axioms:\s*\[([^]]*)\]", line)
                assert axioms and set(axioms[1].split(", ")) <= {"propext", "Quot.sound"}
        print(report.rstrip())
    passed, equal = exact_means()
    print(f"Checked {passed:,} dyadic secants, including {equal} equalities.")
    print(f"Checked {root_controls():,} finite envelope inequalities and {native_moments()} literal native word weights.")
    print(f"Issued {numbered_gate_certificates()} signed-input mean intervals at the registered precision.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    verify(parser.parse_args().lean)
