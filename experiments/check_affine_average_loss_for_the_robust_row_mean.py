"""Literal controls for average-loss certificates on the original registered printers."""

import argparse
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

from affine_average_loss_for_the_robust_row_mean import (
    automatic_affine_mean, numbered_affine_mean, prescribed_affine_mean,
)
from check_large_signed_classes_on_ordinary_gap_and_row_inputs import native_counts
from check_lean_dyadic_thermal_mean import crossing_histogram, upper_power
from check_subcube_loss_bounds_for_the_robust_row_mean import stripped_polynomial
from native_reprint_of_robust_matching_losses import native_parity_weights, raw_parity_rows
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from subcube_loss_bounds_for_the_robust_row_mean import pressure_endpoints


def parity_rows(sites, rhs):
    return [tuple(-v if bit else v for v, bit in zip(sites, word, strict=True))
            for word in product((0, 1), repeat=3) if sum(word) % 2 != rhs]


def loss(rows, word):
    return sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in rows)


def connected_source(k, d, base, residual):
    # Names 2..5 make the inconsistent cycle. Names 6,7 carry the constant packet.
    z = 1
    rows = []
    for i in range(k):
        a, b, c = (8+3*i+j for j in range(3))
        rows.extend(parity_rows((a, b, c), 0))
        rows.append((-z, -a, -b))
    for i in range(4):
        rows.extend(parity_rows((z, 2+i, 2+(i+1) % 4), int(i == 3))*d)
    rows.extend((parity_rows((z, 6, 7), 0)+parity_rows((z, 6, 7), 1))*base)
    names = {abs(v) for row in residual for v in row}
    new = {v: 8+3*k+i for i, v in enumerate(sorted(names))}
    rows.extend(tuple(new[abs(v)] if v > 0 else -new[abs(v)] for v in row) for row in residual)
    rows.extend((-z, -2, -new[v]) for v in sorted(names))
    return rows


def chart_controls():
    rows = [(1, -2, 3), (-1, 2, -4), (4, 3, -2), (-3, -1, 4)]
    gates, count = native_counts(rows)
    words = [dict(enumerate(bits, 1)) for bits in product((0, 1), repeat=4)]
    restrictions = [(tuple(i+1 for i in range(4) if mask >> i & 1), rhs)
                    for mask in range(1, 16) for rhs in (0, 1)]
    compared = rejected = 0
    for first in restrictions:
        for second in restrictions:
            pair = [first, second]
            allowed = [w for w in words if all(sum(w[v] for v in sites) % 2 == rhs for sites, rhs in pair)]
            if not allowed:
                try:
                    prescribed_affine_mean(rows, gates, count, pair)
                except ValueError:
                    rejected += 1
                    continue
                raise AssertionError("accepted disjoint parallel affine constraints")
            report = prescribed_affine_mean(rows, gates, count, pair)
            assert report.expected_loss == F(sum(loss(rows, w) for w in allowed), len(allowed))
            assert report.word in allowed and report.scored_loss == loss(rows, report.word)
            assert report.scored_loss <= report.expected_loss
            assert 1 << (4-report.rank) == len(allowed)
            compared += 1
    for source in ([(-1, -2, -3)], [(1, -2, 3)]):
        lift = RobustMatchingLift(source, 13)
        report = numbered_affine_mean(raw_parity_rows(lift))
        assert report == automatic_affine_mean(source, *native_counts(source))
    return compared, rejected


def replica_bounds():
    checks = 0
    for q in (F(1, 2), F(2, 7), F(5, 19), F(1, 2**503)):
        for values in product(range(5), repeat=3):
            for weights in ((1, 1, 1), (1, 2, 5), (2, 0, 3)):
                z = sum(weights)
                total_loss = sum(w*v for w, v in zip(weights, values))
                mean_weight = sum(w*q**v for w, v in zip(weights, values))/z
                assert mean_weight**z >= q**total_loss
                checks += 1
    return checks


def formal_normalization(executable):
    lean = Path(__file__).resolve().parents[1]/"lean"
    version = subprocess.check_output([executable, "--version"], cwd=lean, text=True)
    if "4.19.0" not in version or "6caaee842e94" not in version:
        raise ValueError("use the pinned Lean 4.19.0 compiler")
    command = [executable, "-t", "0", "--root=."]
    with tempfile.TemporaryDirectory() as compiled:
        env = dict(os.environ, LEAN_PATH=compiled)
        for name in ("RobustQuartet", "RobustModules", "RobustGate", "RobustHub",
                     "RobustWire", "DyadicThermalMean"):
            subprocess.run([*command, "-o", str(Path(compiled)/(name+".olean")), name+".lean"],
                           cwd=lean, env=env, check=True)
        names = ("RobustLift.Dyadic.cold_tangent", "RobustLift.Dyadic.cold_mean_normalization")
        source = "import DyadicThermalMean\n"+"".join(f"#print axioms {n}\n" for n in names)
        report = subprocess.check_output([*command, "--stdin"], input=source, cwd=lean, env=env, text=True)
        for name in names:
            assert f"'{name}' depends on axioms: [propext, Quot.sound]" in report.splitlines()
        print(report.rstrip())


def physical_ratios():
    sources = [[(1, 2, 3)], [(1, 2, 3), (1, -2, -3)],
               parity_rows((1, 2, 3), 1), parity_rows((1, 2, 3), 0)+parity_rows((1, 2, 3), 1)]
    comparisons = fractional = 0
    for source in sources:
        hist = crossing_histogram(source)
        ground = min(hist)
        gates, rows = native_counts(source)
        gate_counts = sorted((2+sum(v > 0 for v in row) for row in source), reverse=True)
        for decorated in (False, True):
            good, bad = native_parity_weights(decorated)
            z = bad/good
            lo, _ = stripped_polynomial(hist, z)
            _, hi = stripped_polynomial(hist, 2*z)
            for free in ((), (((1, 2), 0),), (((1, 2, 3), 1),),
                         (((1, 2), 1), ((2, 3), 0))):
                estimate = prescribed_affine_mean(source, gates, rows, free)
                u, h, lower = estimate.expected_loss, estimate.rank, estimate.old_lower
                d = u.denominator
                largest = 1
                for g in gate_counts[:lower]:
                    largest *= g
                dyadic = d*(h+6*(u-lower)+249*(4*gates+2*u-ground))
                assert dyadic.denominator == 1
                # Dropping the positive perturbation gives a stronger numerical check.
                assert upper_power(F(hi, lo), 249*d) <= dyadic+((largest**d).bit_length()-1)
                comparisons += 1
                fractional += int(d > 1)
    return comparisons, fractional


def growing():
    results = []
    for k in (256, 1280):
        r = k//256
        disjoint = [(3*i+1, 3*i+2, 3*i+3) for i in range(r)]
        for base, d in ((0, k//64), (3*k, (k+5)//10)):
            rows = connected_source(k, d, base, disjoint)
            gates, count = native_counts(rows)
            report = automatic_affine_mean(rows, gates, count)
            assert report.old_lower == base and report.rank == k+4
            assert report.expected_loss == base+d+F(r, 8)
            assert report.scored_loss == loss(rows, report.word) == base+d
            assert report.radius < F(1, 2**22)
            # Inequality for every coordinate cube, discarding the excess-loss charge.
            cube_min = (d + F(3*k, 498) + F(23*base, 10*498))/count
            assert cube_min > F(1, 2**22)
            # All r disjoint positive clauses can fail together on the very same chart.
            lo, hi = pressure_endpoints(len(rows), gates, count, base, base+d+r, report.rank)
            assert (hi-lo)/2 > F(1, 2**22)
            if base:
                assert 32*(base+d) > 3*len(rows)
            results.append((k, base, len(rows), count, float(report.radius), float(cube_min),
                            float((hi-lo)/2), report.scored_loss))
    # Charge at least two bits of entropy beyond the affine restriction per free XOR triple.
    saturation = 0
    for k in range(1, 21):
        for h in range(3*k+7):
            assert max(0, k-h//3)+F(h, 498) >= F(3*k, 498)
            saturation += 1
    assert 5**10 > 2**23
    return results, saturation


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="compile and check the finite normalization with pinned Lean")
    args = parser.parse_args()
    if args.lean:
        formal_normalization(args.lean)
    print("Finite weighted replica comparisons:", replica_bounds())
    print("Nonempty chart comparisons, incompatible restrictions:", chart_controls())
    print("Native gate ratios, including fractional original means:", physical_ratios())
    print("Connected physical estimates and all-cube bounds:", growing())
