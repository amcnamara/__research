"""Integrate the anchored diameter law exactly and test compiled Peres gates."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import cos, sin, sqrt

from pure_clause_subspaces import catalogue


def failure_probability(triple):
    """Each negative-sign event is an interval in the common uniform coordinate."""
    intervals = []
    for real, imaginary in triple:
        mass = (1 - real) / 2
        intervals.append((0, mass) if imaginary >= 0 else (1 - mass, 1))
    boundaries = sorted({0, 1, *(end for interval in intervals for end in interval)})
    total = 0
    for left, right in zip(boundaries, boundaries[1:]):
        # The whole open cell is inside the event or outside it.
        active = sum(lo <= left and right <= hi for lo, hi in intervals)
        if active != 1:
            total += right - left
    return total


def rational_phase(t):
    return (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)


def check_rational_phases():
    minus = (Fraction(-1), Fraction(0))
    phases = {rational_phase(Fraction(p, q)) for p in range(-4, 5) for q in range(1, 5)}
    phases.add(minus)
    count = 0
    for triple in combinations_with_replacement(sorted(phases), 3):
        x, y = map(sum, zip(*triple))
        failure = failure_probability(triple)
        assert failure ** 2 <= 25 * ((x - 1) ** 2 + y ** 2)
        count += 1
    near_tangent = []
    for denominator in (4, 32, 256):
        x, y = rational_phase(Fraction(1, denominator))
        failure = failure_probability(((x, y), (x, -y), minus))
        assert failure == 1 - x
        near_tangent.append(str(failure))
    return count, near_tangent


def check_violated_clause():
    rays, pairs, triads = catalogue()
    origin = (0., 0., 1.)
    one = (0., 0., -1.)
    projections = []
    for ray in rays:
        v = tuple(a + b * sqrt(2) for a, b in ray)
        norm = sum(t*t for t in v)
        projections.append(tuple(t * v[2] / norm for t in v))

    def reflected(indices):
        return tuple(origin[k] - 2 * sum(projections[i][k] for i in indices) for k in range(3))

    gates = []
    # Choose 111 as both the raw assignment and the forbidden pattern.
    flags = [one if i == 7 else origin for i in range(8)]
    for subset in [flags] + [[flags[i] for i in range(8) if (i >> k) & 1] for k in range(3)]:
        partial = subset[0]
        for flag in subset[1:]:
            result = tuple(a+b-o for a, b, o in zip(partial, flag, origin))
            gates.append((partial, flag, result, origin))
            partial = result
        assert partial == one
    for i, j in pairs:
        gates.append((reflected([i]), reflected([j]), reflected([i,j]), origin))
    for i, j, k in triads:
        gates.append((reflected([i]), reflected([j]), reflected([i,j]), origin))
        gates.append((reflected([i,j]), reflected([k]), one, origin))
    assert len(gates) == 120
    results = []
    for angle in (.0, .11, .29, .53, .87, 1.13, 1.45):
        failures = residuals = radial = 0.
        squared = []
        for gate in gates:
            projected = [complex(z, x*cos(angle) + y*sin(angle)) for x, y, z in gate]
            a, b, c, o = projected
            assert abs(a+b-c-o) < 1e-12
            phases = [v / abs(v) if abs(v) > 1e-12 else 1+0j for v in projected]
            a, b, c, o = phases
            triple = [(v.real, v.imag) for v in (a, b, -c)]
            failures += failure_probability(triple)
            residuals += abs(a+b-c-o)
            radial += sum(abs(1-abs(v)) for v in projected)
            squared.extend(abs(v)**2 for v in projected)
        norm = sum(squared)
        n = len(squared)
        delta = sum(abs(q/norm - 1/n) for q in squared) / 2
        assert n == 480 and 1-1e-9 <= failures <= 5*residuals+1e-9
        assert residuals <= radial+1e-9 and radial <= n-norm+1e-9
        assert failures <= 4800*delta+1e-9
        results.append(failures)
    return len(results), min(results), max(results)


if __name__ == "__main__":
    cases, tangent = check_rational_phases()
    print(f"{cases} rational triples, near-tangent failure probabilities {', '.join(tangent)}")
    planes, least, most = check_violated_clause()
    print(f"{planes} projections of 120 gates, expected failed gates {least:.6f} to {most:.6f}")
