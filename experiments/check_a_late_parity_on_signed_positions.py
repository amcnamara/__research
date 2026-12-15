"""Walsh frame identities, real signed parity slots and affine symmetrization."""
from collections import Counter
from itertools import product
from math import log, sqrt

import numpy as np

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from check_late_queries_with_an_abrupt_measured_stop import physical
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from prefix_energy_of_a_recombined_late_query import norms, read, schedule, score
from the_price_of_hidden_word_parities import cap, code, divergence, geometric, transforms


def advice():
    for k in (1, 2, 3, 4, 6):
        s = 2**k
        C = code(k)
        assert np.array_equal(C.T@C, s*np.eye(s-1))
        assert np.array_equal(C@C.T, s*np.eye(s)-1)
        for beta in (0, .001, 1/s, .25, .75, 1):
            P = (1-beta)/s+beta*np.eye(s)
            assert np.allclose(P@C, beta*C)
            info = sum(t*log(t*s, 2) for t in P[0] if t)
            assert abs(info-cap(k, beta, 0)) < 1.e-12
    # A noncommuting example. Three Pauli measurements on one qubit.
    pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
    H = np.einsum("ij,jkl->ikl", code(2), pauli)/3
    assert np.allclose(H.mean(axis=0), 0)
    assert np.allclose(H@H, np.eye(2)/3)
    rho = (np.eye(2)+sqrt(3)*H)/2
    assert np.allclose(rho@rho, rho) and np.allclose(rho.mean(axis=0), np.eye(2)/2)
    beta = np.trace(rho@H, axis1=1, axis2=2).real.mean()
    assert .56 < beta < .59 and cap(2, beta, 0) < 1
    print("qubit", beta, cap(2, beta, 0))
    for k in (24, 100):
        for beta in (.25, .01):
            exact = divergence(beta+(1-beta)*2**-k, 2**-k)
            assert abs(exact-cap(k, beta, 0)) < 1.e-12
            capped = cap(k, beta, 2**-20)
            weak = geometric(k, beta, 2**-40)
            assert 0 < weak < capped < exact
            print("rates", k, beta, exact, capped, weak)


def frame():
    # Test the frame on the full Cartesian product conditional on each
    # of the four words, without materializing its 131072-square matrix.
    G, y, raw = physical()
    B = G[y == 1][:, y == -1]
    C = code(2)
    n = len(B)
    F = np.array([[z[a] for a in sorted(z)] for z in raw])
    sides = np.array([F[y == 1], F[y == -1]])
    indices = np.where(C > 0, 0, 1)

    def project(v):
        out = np.zeros_like(v)
        for i, j in product(range(4), repeat=2):
            cur = v[j]
            for t in range(3):
                if C[i, t] != C[j, t]:
                    crossing = B if C[i, t] == 1 else B.T
                    cur = np.moveaxis(np.tensordot(crossing, cur, axes=(1, t)), 0, t)
            out[i] += cur/4
        return out

    U = np.random.default_rng(4715).normal(size=(4, n, n, n, 2))
    V = U/np.linalg.norm(U)
    base = project(V)
    assert 0 < np.sum(V*base) < 1
    total = base.copy()
    for c in C.T:
        z = c[:, None, None, None, None]
        total += z*project(V*z)
    assert np.allclose(total, V)
    w = np.ones_like(V)/sqrt(V.size)
    assert np.allclose(project(w), w)

    # Apply phase bits in histories other than the requested history.
    # Both memory branches are addressed at once. Each body part uses
    # a Hermitian contraction, here the reflection X in the qubit basis.
    H = np.zeros_like(V)
    low = np.zeros_like(V)
    for j in range(3):
        h = (j+1) % 3
        d = [4, 5, 4][j]
        t = sorted(raw[0]).index((0, j % 2, 0, d))
        bits = sides[indices[:, h], :, t]
        shape = [4, 1, 1, 1]
        shape[h+1] = n
        phi = (1-2*bits).reshape(shape)
        response = np.stack((w[..., 1]*phi, w[..., 0]*phi), axis=-1)
        z = C[:, j, None, None, None, None]
        H += z*response/3
        low += z*project(response)/3
    assert np.linalg.norm(low) <= 1/sqrt(3)+1.e-12
    assert abs(np.sum(w*low)) < 1.e-12
    assert np.linalg.norm(H-low) > .01
    print("tensor", V.size//2, np.linalg.norm(low), np.linalg.norm(H-low))


def signed():
    # Four histories. History zero is a known constant. The other three
    # are precisely the nonempty parities of a two-bit secret.
    host = Shift(2, 12, (0,)*7+(1,), 2)
    locations = {a: host.n+slot(host.n, c) for c, a in host.banks.items()}

    def encode(u, v):
        return ((16*u, 2+16*u), (48-16*v, 52-16*v), (4048, 4043))

    pairs = [(encode(u, u), encode(v, v ^ j))
             for u, v, j in product(range(4), range(4), (1, 2))]
    C = code(2)
    words = 0
    digits = []
    for a in range(len(pairs)):
        for sym in C:
            data = (pairs[0],)+tuple(pairs[(a+3*j) % len(pairs)][::b]
                                    for j, b in enumerate(sym))
            for i in (1, 2, 3):
                both = public_rows(host, data, host.history(i))
                expected = int(sym[i-1] < 0)
                assert [q for q, *_ in host.receive(both, i)] == [expected]*2
                words += 2
                for side in both:
                    offsets = dict((p, t) for p, t, _ in side[host.mark:])
                    z = [2*offsets.get(locations[i, 0, p, 0, d, 0], 1)-1
                         for p in (0, 1) for d in (4, 5)]
                    assert np.prod(z) == sym[i-1]
                digits.append(z)
    assert words == 768
    # Read only the first parity accurately, use constant plus elsewhere.
    phase, gates = schedule(np.array(digits), 32, 1.)
    out, hist = read(np.tile([1., 0.], (len(digits), 1)), phase, gates)
    assert np.allclose(score(out, 1.).reshape(-1, 4, 3), C)
    response = np.ones_like(C)
    response[:, 0] = C[:, 0]
    clocks = norms(hist).reshape(-1, 4, 3).mean(axis=0)
    clocks[:, 1:] = 0
    costs = [clocks[C == v].mean() for v in (1, -1)]
    assert costs[0] > 100*costs[1]
    maps = list(transforms(2))
    assert len(maps) == 24
    seen = []
    for m, j in product(range(4), range(3)):
        views = Counter((perm[m], dual[j]) for perm, dual, _ in maps)
        assert len(views) == 12 and set(views.values()) == {2}
        signed = [C[m, j]*response[perm[m], dual[j]]*fix[j]
                  for perm, dual, fix in maps]
        assert Counter(signed) == {1: 16, -1: 8}
        seen.append([sum((clocks[u, v] for u, v in views if C[u, v] == b))/6
                     for b in (1, -1)])
    assert np.allclose(seen, costs)
    # Shifts alone preserve a bad requested column.
    by_shift = np.mean(C*response, axis=0)
    assert np.array_equal(by_shift, [1, 0, 0])
    print("physical", words, len(maps), costs, sqrt(np.prod(costs)), by_shift)


if __name__ == "__main__":
    advice()
    frame()
    signed()
