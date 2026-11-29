"""Independent local amplitudes, graph parity distributions, and complete native outputs."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random

import numpy as np

from check_four_terminals_for_pinned_plane_matchings import CUBIC_NO, exact_solutions, prism_source
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from parity_weight_of_the_planar_cubic_sat_tensor_bank import (
    certify_exterior, disk_axes, equal_axis_value, optimum_interval)
from regular_completions_on_half_clique_permissions import color_from_half_set, half_set_from_color


def local_tensor(kind):
    tensor = np.zeros((2,2,2), dtype=complex)
    for word in product(range(2), repeat=3):
        tensor[word] = int(len(set(word)) == 1) if kind == "E" else int(sum(word) == 1)
    return tensor


def transform(tensor, matrices):
    return np.einsum("ai,bj,ck,ijk->abc", *matrices, tensor)


def output_parity(tensor):
    mass = [0., 0.]
    for w in product(range(2), repeat=3):
        mass[sum(w)%2] += float(abs(tensor[w])**2)
    return np.array(mass)/sum(mass)


def unitary_from_axis(z, s, phase=1):
    # U^* Z U has diagonal z,-z and upper-right entry s*phase.
    a = np.sqrt((1+z)/2)
    return np.array(((a, s*phase/(2*a)), (-s*np.conj(phase)/(2*a), a)))


def bank(rows, frames):
    eq, one = local_tensor("E"), local_tensor("W")
    variables = [[] for _ in rows]
    clauses = []
    for j, row in enumerate(rows):
        matrices = [frames[v,j] for v in row]
        clauses.append(output_parity(transform(one, [u.conj() for u in matrices])))
        for v, u in zip(row, matrices, strict=True):
            variables[v].append(u)
    return [output_parity(transform(eq, matrices)) for matrices in variables] + clauses


def analytic_moments(axes):
    z = [n[0] for n in axes]
    u = [n[1] for n in axes]
    equality = np.real(prod(u))
    clause = -prod(z) + 2/3*sum(z[i]*np.real(u[i-1]*np.conj(u[i-2])) for i in range(3))
    return equality, clause


def literal_amplitudes():
    result = Counter()
    rng = Random(3103)
    for _ in range(850):
        axes, gates = [], []
        for i in range(3):
            z, s = disk_axes(Fraction(rng.randrange(1, 41), 41))
            real, imag = disk_axes(Fraction(rng.randrange(42), 41))
            phase = complex(rng.choice((-1,1))*real, rng.choice((-1,1))*imag)
            z, s = float(z)*rng.choice((-1,1)), float(s)
            u = unitary_from_axis(z, s, phase)
            assert np.allclose(u@u.conj().T, np.eye(2))
            axes.append((z,s*phase))
            gates.append(u)
        for kind, moment in zip(("E","W"), analytic_moments(axes), strict=True):
            operators = gates if kind == "E" else [u.conj() for u in gates]
            transformed = transform(local_tensor(kind), operators)
            p = output_parity(transformed)
            assert abs(p[0]-p[1]-moment) < 1e-12
            result["direct transformed amplitudes"] += 8
            result["unitary parity identities"] += 1
    return result


def bounds():
    result = Counter()
    (zl,zh), (lo,hi) = optimum_interval()
    assert Fraction(355248553489,10**12) < zl < zh < Fraction(355248553490,10**12)
    assert Fraction(715819338977,10**12) < lo < hi < Fraction(715819338978,10**12)
    assert equal_axis_value(Fraction(2,11)) == Fraction(5461096000437,7629394531250)
    assert equal_axis_value(Fraction(2,11)) > Fraction(5,7)
    # Check the analytic curvature and strict averaging margin at rational points.
    for i in range(128):
        z, s = disk_axes(Fraction(i, 512))
        assert z < Fraction(1,2)
        hessian = (2*s-3*s**3-s**4)/(1+s**3)**2
        assert hessian < -Fraction(1,6)
        assert 2*z-3*z**3 >= 0 and z*(27*z*z-20) <= 0
        result["rational curvature controls"] += 1
    for scale in (1<<18,1<<20):
        summary = certify_exterior(scale)
        assert summary["visited"] == 2*(summary["certified leaves"]+summary["outside ordered chamber"])-1
        result["certified full-box traversals"] += 1
        result["integer boxes visited"] += summary["visited"]
    return result


def full_networks():
    result = Counter()
    rng = np.random.default_rng(405)
    (_, _), (lo, hi) = optimum_interval()
    cap = float(hi)
    z, s = disk_axes(Fraction(2,11))
    homogeneous = unitary_from_axis(float(z), float(s))
    near = float(equal_axis_value(Fraction(2,11)))
    for rows in (prism_source(4), prism_source(6), CUBIC_NO, prism_source(12), prism_source(18)):
        m = len(rows)
        incidences = [(v,j) for j,row in enumerate(rows) for v in row]
        for repeat in range(8):
            frames = {}
            for incidence in incidences:
                if repeat == 0:
                    frames[incidence] = homogeneous
                elif repeat == 1:
                    frames[incidence] = np.eye(2)
                else:
                    axial = rng.uniform(-1,1)
                    phase = np.exp(2j*np.pi*rng.random())
                    frames[incidence] = unitary_from_axis(axial, np.sqrt(1-axial**2), phase)
            laws = bank(rows, frames)
            largest = prod(max(p) for p in laws)
            assert largest <= cap**m*(1+1e-12)
            if repeat == 0:
                assert abs(largest/near**m-1) < 1e-12
            if repeat == 1:
                assert abs(largest*2**m-1) < 1e-12
                assert abs(prod(p[0]-p[1] for p in laws)) < 1e-12
            if m <= 6:
                probs = np.array([prod(p[c] for p,c in zip(laws,w,strict=True))
                                  for w in product(range(2), repeat=2*m)])
                assert np.isclose(probs.sum(), 1) and np.isclose(probs.max(), largest)
                for top in (1, 7, 16):
                    assert sum(np.sort(probs)[-top:]) <= top*cap**m*(1+1e-12)
                outcomes = np.arange(1 << (2*m))
                center = sum(int(p[1]>p[0])<<i for i,p in enumerate(reversed(laws)))
                for radius in range(3):
                    hit = sum(probs[i] for i in outcomes if int(i^center).bit_count() <= radius)
                    assert hit <= sum(comb(2*m,j) for j in range(radius+1))*cap**m*(1+1e-12)
                result["complete parity patterns"] += len(probs)
            result["independent network frames"] += 1
    return result


def compiled_words():
    rows = prism_source(6)
    source = CubicOccurrenceCompletion(rows)
    result = Counter()
    choices = exact_solutions(rows,3)
    assert len(choices)==3 and len(source.graph)==456 and len(source.pins)==264
    for i, chosen in enumerate(choices):
        colors = source.lift(chosen, Random(811+i))
        assert source.decode(colors) == chosen
        factor, half = half_set_from_color(source.graph, colors)
        assert source.pins <= factor and color_from_half_set(source.graph, factor, half) == colors
        result["complete cubic lifts"] += 1
        result["verified occurrence bundles"] += len(source.links)
        if i == 0:
            word, total, loss = packed_native_word(len(source.graph), half, factor)
            assert word.sites > 0 and loss == 0
            result["perfect native rows"] += total
    return result


if __name__ == "__main__":
    for test in (literal_amplitudes, bounds, full_networks, compiled_words):
        print(test.__name__, dict(test()), flush=True)
