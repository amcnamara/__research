"""Classical records and pure programs tested through the same full disclosure."""

from fractions import Fraction
from itertools import combinations
from math import asin, comb, cos, sin, sqrt

import numpy as np

from approximate_prism_interfaces_against_disclosure import (
    classical_cut, marked_laws, ordinary, outer, shared_vacuum, trace_error,
    two_bases, uniform_layers,
)
from check_coherent_prism_choices_against_file_disclosure import random_plan


def two_arm_controls():
    count = 0
    for b in (7, 8, 11, 17, 32, 53):
        u = np.ones(b)/sqrt(b)
        ref = 2*np.outer(u, u)-np.eye(b)
        xi = np.tile(u, 2)/sqrt(2)
        proj = np.kron(np.eye(2), (np.eye(b)-np.outer(u, u)))
        normals = proj/sqrt(1-1/b)
        for t in (1, 2):
            angle = 2*t*asin(1/sqrt(b))
            gain = sin(angle)*(1+cos(angle))/(2*sqrt(2))
            assert gain > 0
            queries = [(np.kron(np.eye(2), ref), np.arange(2*b))]*t
            ideal, _ = marked_laws(xi, queries, b)
            # The literal terminal phase query omits the final diffuser.
            final = np.kron(np.eye(2), ref)

            def columns(disclosed):
                flat = disclosed.reshape(2*b, 2*b, 2*b)
                return (proj@final@np.einsum('ijk,k->ij', flat, final@xi).T).T

            assert np.max(abs(columns(ideal)-gain*normals/b)) < 1e-11
            for protocol in (shared_vacuum, classical_cut, two_bases):
                actual = protocol(xi, queries, b)
                error = max(trace_error(ideal[h], actual[h]) for h in (0, 1))
                x = columns(actual)
                vals = np.linalg.svd(x, compute_uv=False)
                rank = sum(vals > 1e-10)
                assert rank >= 2*(b-1)*(1-2*error/gain)-1e-9
                # The mixed b-dimensional program can exceed b in this test.
                if protocol is two_bases:
                    assert rank == 2*(b-1) > b
                if protocol is shared_vacuum:
                    assert np.linalg.matrix_rank(actual[0].sum(axis=0), tol=1e-10) <= 2*b-1
                assert np.linalg.norm(x-columns(ideal), axis=1).sum() <= 4*error+1e-10
                count += 1
    print("Two-arm programs and excitation-column tests", count)
    b, t = 1 << 60, 1 << 20
    angle = 2*t*asin(1/sqrt(b))
    gain = sin(angle)*(1+cos(angle))/(2*sqrt(2))
    print("Dimension/b at four and twelve times t^2/b", [
        2*(1-1/b)*(1-2*c*t*t/(b*gain)) for c in (4, 12)])


def grouped_pairs():
    total = 0
    for n in (3, 5, 7):
        for layer in uniform_layers(n):
            size = len(layer)
            d = np.array([[(a^b).bit_count() for b in layer] for a in layer])
            for t in (1, 2, 3):
                # One inactive coordinate keeps near complements far apart.
                gram = (1-2*d/(n+1))**t
                r = (1-4/(n+1))**t
                assert abs(np.max(abs(gram-np.eye(size)))-r) < 1e-12
                group_sizes = range(1, size+1) if n <= 5 else (1, 2, 3)
                for length in group_sizes:
                    for group in combinations(range(size), length):
                        top = np.linalg.eigvalsh(gram[np.ix_(group, group)])[-1]
                        assert top <= 1+(length-1)*r+1e-10
                        total += 1
            # Realize the pair with smallest possible distance from a complement.
            assert np.max(d) == n-1 and all(w.bit_count() == layer[0].bit_count() for w in layer)
    n, t = 1073741825, 1024
    r = (1-4/(n+1))**t
    lower = 1-(2-r)*(t/(n-2*t+2))/(1-r)
    assert .749 < lower < .751
    print("Grouped records and large classical fraction", total, lower)
    n, t = 4097, 8
    error = Fraction(t, n-2*t+2)+Fraction(t, n//2+1)
    r = Fraction(n-3, n+1)**t
    layer = comb(n, n//2)
    required = (1-error*(2-r)/(1-r))*layer
    labels = -(-required.numerator//required.denominator)
    print("n=4097, t=8, error, fraction, classical bits lower/upper and quantum bits",
          error, float(required/layer), (labels-1).bit_length(), (2*layer-1).bit_length(),
          (comb(n, t)-1).bit_length())


def nonuniform_tags():
    """A changed label law can have lower rejection than its uniform surrogate."""
    size = 5
    template = np.ones((size, size+1))/sqrt(size+1)
    for i in range(size):
        template[i, i] *= -1
    alpha = 4/(size+1)
    ideal = outer(template)/size
    count = improved = 0
    for m in range(1, size):
        for selected in combinations(range(size), m):
            records = template[list(selected)]
            quality = np.abs(template@records.T)**2
            labels = quality.argmax(axis=1)
            deficit = 1-quality.max(axis=1)
            capped = np.minimum(deficit, alpha)
            assert capped.mean()+1e-12 >= alpha*(1-m/size)
            for j in range(size):
                q = np.ones(size)/(2*size)
                q[j] += .5
                simulated = outer(records[labels])*q[:, None, None]
                eps = trace_error(ideal, simulated)
                assert capped.mean() <= q@capped+eps*alpha+1e-12
                assert q@deficit <= eps+1e-12
                assert m/size+1e-12 >= 1-(1+alpha)*eps/alpha
                improved += int(q@deficit < deficit.mean()-1e-10)
                count += 1
    assert improved
    print("Changed tag probabilities and lower rejection than uniform", count, improved)


def adjacent_record():
    rng = np.random.default_rng(1720)
    total = 0
    for n in (3, 5, 7, 9):
        layers = uniform_layers(n)
        size = len(layers[0])
        for t in (1, 2, 3):
            for _ in range(4):
                start, queries = random_plan(rng, n, t)
                vectors = [ordinary(start, queries, layer)/sqrt(size) for layer in layers]
                states = [outer(v) for v in vectors]
                for h in (0, 1):
                    incidence = np.asarray([[int((x^y).bit_count() == 1)
                                             for y in layers[1-h]] for x in layers[h]])
                    assert min(incidence.sum(axis=1)) == max(incidence.sum(axis=0)) == n//2+1
                    changed = np.einsum('ab,bij->aij', incidence, states[1-h])/(n//2+1)
                    error = trace_error(states[h], (states[h]+changed)/2)
                    assert error <= 2*t*t/(n//2+1)+1e-10
                    if t <= n//2:
                        mean = incidence@vectors[1-h]/(n//2+1)
                        cost = np.linalg.norm(mean-vectors[h])+(1-np.linalg.norm(mean)**2)/2
                        assert error <= cost/2+1e-10
                        assert cost/2 <= t/(n-2*t+2)+t/(n//2+1)+1e-10
                    total += 1
    print("Full records with random adjacent correction", total)


if __name__ == "__main__":
    two_arm_controls()
    grouped_pairs()
    nonuniform_tags()
    adjacent_record()
