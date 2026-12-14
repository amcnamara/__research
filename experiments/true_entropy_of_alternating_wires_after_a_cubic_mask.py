"""Compare true transmission entropy with coherent frequency cutoffs."""
from math import log2, sqrt
from fractions import Fraction

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import cubes, signs


def h(r):
    return sum(-v*log2(v) for v in (r, 1-r) if v)


def random_unitary(rng):
    z = rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4))
    return np.linalg.qr(z)[0]


def circuit(count):
    """Wire alternates between parties. Use the true, unmeasured input."""
    assert count % 2 == 0
    a, b = (1, 2) if count == 2 else (2, 2)
    dim = 2*a*b
    rng = np.random.default_rng(20)
    if count == 2:
        start = np.array([2, 0, 0, 1])/sqrt(5)
        gates = [np.linalg.qr(rng.normal(size=(4, 4)))[0], np.eye(4)]
    else:
        start = rng.normal(size=dim) + 1j*rng.normal(size=dim)
        start /= np.linalg.norm(start)
        gates = []
        for _ in range(count//2):
            # Global order is wire, left private, right private.
            joint = np.kron(random_unitary(rng), np.eye(2))
            gates.append(joint.reshape((2,)*6).transpose(0, 2, 1, 3, 5, 4).reshape(dim, dim))
            gates.append(np.kron(random_unitary(rng), np.eye(2)))
    unit = np.eye(dim)
    maps = unit[None, :, :]
    energy = np.zeros(1)
    true_cost = 0.
    check = np.eye(dim)
    phase = .78
    comm = 0.
    last = None
    for gate in gates:
        before = (unit@start).reshape(2, -1)
        rho = before@before.conj().T
        p, basis = np.linalg.eigh(rho)
        assert p.min() > 1e-10
        w = -np.log2(p)
        true_cost += p@w
        P = np.stack([np.kron(np.outer(z, z.conj()), np.eye(a*b)) for z in basis.T])
        transported = unit.conj().T@P[0]@unit
        if last is not None:
            comm = max(comm, np.linalg.norm(transported@last-last@transported))
        last = transported
        check = gate@(np.exp(1j*phase*w)@P.reshape(2, -1)).reshape(dim, dim)@check
        maps = np.concatenate([(gate@v)@maps for v in P])
        energy = np.r_[energy+w[0], energy+w[1]]
        unit = gate@unit
    assert comm > .01
    assert np.linalg.norm(np.tensordot(np.exp(1j*phase*energy), maps, 1)-check) < 1e-11
    assert np.linalg.norm(maps.sum(axis=0)-unit) < 1e-11
    assert abs(np.exp2(-energy).sum()-1) < 1e-11
    out = unit@start
    paths = maps@start
    derivative = np.vdot(out, energy@paths).real
    diagonal = energy@(np.linalg.norm(paths, axis=1)**2)
    # Integrate squared norms of all strict high-frequency tails.
    order = np.argsort(energy)
    sorted_cost = energy[order]
    lengths = np.diff(np.r_[0., sorted_cost])
    norms = np.linalg.norm(np.cumsum(paths[order[::-1]], axis=0), axis=1)[::-1]**2
    integral = lengths@norms
    assert abs(derivative-true_cost) < 1e-9
    assert abs(integral-true_cost) < 1e-9
    assert abs(diagonal-true_cost) > .01
    if count <= 8:
        G = (paths.conj()@paths.T).real
        assert abs((np.minimum.outer(energy, energy)*G).sum()-true_cost) < 1e-10
        assert abs((np.abs(np.subtract.outer(energy, energy))*G).sum()) < 1e-10
    best, hard = 0., 0.
    for L in np.r_[sorted_cost[:6], np.linspace(.01, 2*energy.max(), 85), sorted_cost[::32]]:
        filtered = np.tensordot(np.maximum(0., 1-energy/L), maps, 1)
        active = int((energy < L).sum())
        assert active == 0 or log2(active) < L
        # Both endpoints of the schedule put the wire on the left.
        op = filtered.reshape(2*a, b, 2*a, b).transpose(0, 2, 1, 3).reshape((2*a)**2, b*b)
        assert np.linalg.matrix_rank(op, tol=1e-10) <= active
        assert np.linalg.norm(filtered, ord=2) <= 1+1e-10
        ratio = L*np.linalg.norm(out-filtered@start)**2/true_cost
        best = max(best, ratio)
        assert ratio <= 1+1e-10
        hard = max(hard, np.linalg.norm(maps[energy < L].sum(axis=0), ord=2))
    print("sends", count, "paths", len(paths), "true %.9f measured %.9f" % (true_cost, diagonal),
          "comm %.6f cutoff %.6f hard norm %.6f" % (comm, best, hard))
    return hard


def many():
    # The unchanged wire has only two trajectories, regardless of round count.
    rounds = 2**20
    for r in (1/2, 1/rounds, 1/rounds**2):
        eigen = np.array([1-r, r])
        totals = -rounds*np.log2(eigen)
        paid = rounds*h(r)
        assert abs(totals@eigen-paid) < 1e-9
        L = totals[1]
        err = eigen@np.minimum(1., totals/L)**2
        assert err <= paid/L + 1e-12
        if r == 1/2:
            assert L == paid and err == 1
        print("unchanged", rounds, "r", r, "fraction %.9f" % (err*L/paid))


def mask(bits, r):
    """Keep the first coin. Condition on the public mask, sum over every input."""
    f = cubes(bits)
    q = len(f)
    X = np.arange(q)
    want = signs(q)[:, f]
    # The wire has a private vacuum word and one word per active prefix.
    # All input words label orthogonal flags. The first coin separates paths.
    wire = np.zeros(q, int)
    observed = 0.
    for i in range(bits-1):
        wire ^= X & (1 << i)
        masses = np.r_[1-r, r*np.bincount(wire)/q]
        masses = masses[masses > 0]
        observed += -masses@np.log2(masses)
        assert np.allclose(observed, (i+1)*h(r)+r*(i+1)*(i+2)/2)
    wire ^= X & (1 << (bits-1))
    returned = signs(q)[:, f[wire]] * sqrt(r)
    wire ^= X & (1 << (bits-1))
    for i in reversed(range(bits-1)):
        masses = np.r_[1-r, r*np.bincount(wire)/q]
        masses = masses[masses > 0]
        observed += -masses@np.log2(masses)
        wire ^= X & (1 << i)
    assert (wire == 0).all()
    final = np.stack((np.full_like(returned, sqrt(1-r)), returned), axis=-1)
    rho = final[..., None]*final[:, :, None, :]
    bias = (want*(rho[:, :, 0, 1]+rho[:, :, 1, 0])).mean()
    assert abs(bias-2*sqrt(r*(1-r))) < 1e-12
    rho[:, :, 0, 1] = rho[:, :, 1, 0] = 0
    assert not (want*(rho[:, :, 0, 1]+rho[:, :, 1, 0])).any()
    assert abs(observed-(bits-1)*(2*h(r)+bits*r)) < 1e-10
    print("late", bits, "masks", want.size, "r", r,
          "bias %.9f entropy %.9f" % (bias, observed))


def floor_price():
    # Worst-case finite statement at the parent width. The cut threshold
    # and truncation parameters are analysis tools, not communicated.
    m, L, g = 4097, 64, 2048
    r = Fraction(1, 1+m*m)
    beta = Fraction(2*m, 1+m*m)
    xi = Fraction(1, 2**40)
    eps_digits = 4*(4*L+40)+2
    assert 3*2**(16*L)*xi.denominator**4 < 2**eps_digits
    assert m*(m+1)//2 < 2**24
    margin = m-(g+2*eps_digits+24)
    # At this width a 64-bit cutoff loses the entropy comparison.
    L = 32
    eps_digits = 4*(4*L+40)+2
    assert 3*2**(16*L)*xi.denominator**4 < 2**eps_digits
    assert margin < 0
    margin = m-(g+2*eps_digits+24)
    assert margin > 600
    assert Fraction(1, 2**margin) < beta/8
    assert (m-1)*(2*Fraction(1, 2**20)+xi) <= g*beta/8
    lo = L*g*beta**2/16
    paid = (m-1)*(2*h(float(r))+m*float(r))
    assert .00097 < lo < paid < 1.02
    print("spread", m, "margin", margin, "lower %.10f paid %.10f" % (float(lo), paid))


if __name__ == "__main__":
    worst = max(circuit(n) for n in (2, 4, 8, 12))
    assert worst > 1.001
    many()
    for width in (3, 5, 7, 9):
        for rate in (1/2, 1/(1+width**2)):
            mask(width, rate)
    floor_price()
