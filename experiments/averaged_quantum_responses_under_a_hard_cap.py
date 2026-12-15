"""Spectral responses, two-point tilts, and the actual cost of public schedules."""

from math import exp, log, log2, sqrt
from itertools import product

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import signs, cubes
from checking_joint_advice_against_a_fresh_pair_of_masks import exchange
from one_quantum_advice_block_for_every_late_question import h2


def div(b, r):
    if b == 0:
        return -log2(1-r)
    if b == 1:
        return -log2(r)
    return b*log2(b/r)+(1-b)*log2((1-b)/(1-r))


def scalar(a, eps, beta):
    r = (eps-a*a)/(1-a*a)
    b = (beta-a)/(1-a)
    assert 0 < r < b <= 1
    return div(b, r)


def sample_envelope(eps, beta):
    # An upper approximation to the one-dimensional infimum only.
    u = np.linspace(0, 1, 10001)[:-1]
    vals = np.array([scalar(z*sqrt(eps), eps, beta) for z in u])
    return u[vals.argmin()], min(vals)


def tilt_checks():
    rng = np.random.default_rng(1613)
    count = 0
    for k in range(2, 17):
        for _ in range(96):
            x = np.r_[0., rng.random(k-2), 1.]
            q = rng.random(k)
            q /= q.sum()
            mu, s = q@x, q@(x*x)
            beta = .7+.3*sqrt(s)
            true = (1-beta)*q
            true[-1] += 1-true.sum()
            assert true@x >= beta-1e-12
            a = (mu-s)/(1-mu)
            b, r = (beta-a)/(1-a), (s-a*a)/(1-a*a)
            t = log(b*(1-r)/(r*(1-b)))/(1-a)
            lhs = q@np.exp(t*(x-1))
            ref = (1-r)*exp(t*(a-1))+r
            assert lhs <= ref+1e-12
            kl = true@np.log2(true/q)
            price = scalar(a, s, beta)
            assert price <= kl+1e-10
            assert abs((t*(beta-1)-log(ref))/log(2)-price) < 1e-11
            # The comparison measures on {a,1} attain this price.
            assert abs((1-r)*a*a+r-s) < 1e-12
            assert abs((1-b)*a+b-beta) < 1e-12
            count += 1
    print("scalar tilts", count)


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    assert min(p) > -1e-11 and abs(sum(p)-1) < 1e-11
    z = p[p > 1e-10]
    return -z@np.log2(z)


def bell(bits, rare, keep):
    d = 1 << bits
    x = np.arange(d)
    s = signs(d)
    y = cubes(bits)[keep]
    D = len(y)
    # Basis 0 is the vacuum. The remaining d sites encode |i,i>.
    # Measure both translations, and make one sign fair on the vacuum.
    data = np.column_stack([np.full(D, sqrt(1-rare)), sqrt(rare/d)*s[y]])
    pure = data[:, :, None]*data[:, None, :]
    mixed = pure.copy()
    mixed[:, 0, 1:] = 0.
    mixed[:, 1:, 0] = 0.
    moments = []
    for law in (pure, mixed):
        average = law.mean(0)
        moments.append(entropy(average)-np.mean([entropy(a) for a in law]))
        for j, label in enumerate(y):
            # Accumulate Y by every public mask. Compare its entire block.
            Y = np.zeros((1+d, 1+d))
            for mask in x:
                Y[1+x, 1+(x ^ mask)] += s[label, mask]/d
                score = law[j, 1+x, 1+(x ^ mask)].sum()*s[mask, label]
                assert abs(score-rare) < 1e-12
            assert np.allclose(Y@Y, Y)
            assert np.allclose(Y[1:, 1:], np.outer(s[label], s[label])/d)
            # The threshold at beta/h has exactly this projector.
            w, v = np.linalg.eigh(Y)
            P = v[:, w > rare/bits]
            assert np.allclose(P@P.T, Y)
            assert abs(np.trace(Y@law[j])-rare) < 1e-12
            assert abs(np.trace(Y@Y@average)-rare/D) < 1e-12
    mass = rare*(1-1/D)
    assert abs(moments[0]-h2(mass)-mass*log2(D-1)) < 1e-12
    assert abs(moments[1]-rare*log2(D)) < 1e-12
    info = div(rare, rare/D)
    assert info <= min(moments)
    fraction, price = sample_envelope(rare/D, rare)
    assert 0 < price <= info
    print(bits, "kept", D, "coherent %.9f mixed %.9f threshold %.9f" %
          (*moments, info), "grid optimum %.4f %.9f" % (fraction, price))


def two_way():
    # Left starts with bit x_0 and qubit A; right starts with the remaining
    # two bits and B. Each mask specifies local transformations. A crosses
    # the cut twice. Stabilize the input ensemble only after building Y.
    rng = np.random.default_rng(713)
    def unit(n):
        return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]
    signs0 = signs(8)[:, cubes(3)]
    operators = []
    for mask in range(8):
        left = [unit(2) for _ in range(2)]
        right = [unit(4) for _ in range(4)]
        operators.append([exchange(left[x % 2], right[x//2])[0]
                          for x in range(8)])
    op = np.asarray(operators)
    Y = (signs0[:, :, None, None]*op).mean(0)
    assert max(np.linalg.norm(a@b-b@a) for a,b in product(op[:,0], repeat=2)) > 1.
    v, basis = np.linalg.eigh(Y)
    states = basis[:, :, -1]
    rho = states[:, :, None]*states.conj()[:, None, :]
    law = np.array([0, 0, 0, 1, 1, 1, 1, 1])/5
    sigma = np.einsum("i,ijk->jk", law, rho)
    beta = law@v[:, -1]
    q = np.diagonal(basis.conj().transpose(0,2,1)@sigma@basis,
                    axis1=1, axis2=2).real
    eps = law@(q*v**2).sum(1)
    assert abs(eps - law@np.trace(sigma@Y@Y, axis1=1, axis2=2).real) < 1e-12
    actual = np.trace(rho@op, axis1=2, axis2=3).real
    assert abs(beta-(actual*signs0).mean(0)@law) < 1e-12
    assert beta > sqrt(eps)
    p = law@(q*abs(v)).sum(1)
    a = (p-eps)/(1-p)
    bound = scalar(a, eps, beta)
    kl = -law@np.log2(q[:, -1])
    assert bound <= kl <= entropy(sigma)+1e-10
    print("two-way beta %.8f moment %.8f tilt %.8f KL %.8f Holevo %.8f" %
          (beta, eps, bound, kl, entropy(sigma)))


def public():
    # First verify dense transmission of all four two-bit labels over one qubit.
    # Subsequent sends use independent shared pairs and a fixed pad on odd widths.
    z, x = np.diag([1, -1]), np.array([[0, 1], [1, 0]])
    bell0 = np.eye(2).ravel()/sqrt(2)
    tags = np.array([np.kron(np.linalg.matrix_power(x, j & 1) @
                           np.linalg.matrix_power(z, j >> 1), np.eye(2)) @ bell0
                     for j in range(4)])
    assert np.allclose(tags @ tags.T, np.eye(4))
    b, n = 9, 512
    words = np.arange(n)
    labels = signs(n)[:, cubes(b)]
    rng = np.random.default_rng(513)
    # On good masks gather all flags at the middle. On each other mask
    # compute a product of signs on opposite banks of a public broken cut.
    group = np.zeros((b-1, n))
    bills = np.zeros((n, b-1), dtype=int)
    for a in range(n):
        if a < 64:
            bills[a] = [(min(k,b-k)+1)//2 for k in range(1, b)]
            continue
        j = 3 + a % 4
        bills[a] = [(k+1)//2 if k < j else (b-k+1)//2 if k > j else 0
                    for k in range(1, b)]
        assert np.array_equal(np.flatnonzero(bills[a] == 0), [j-1])
        matrix = labels[a].reshape(-1, 1 << j)
        right = rng.choice([-1, 1], matrix.shape[0])
        left = np.where(right @ matrix >= 0, 1, -1)
        score = labels[a]*left[words % (1<<j)]*right[words >> j]
        group[j-1] += score/n
    assert (bills > 0).all(1).sum() == 64
    energy = (group**2).mean(1)
    # The conditional-law cancellation test is on the full sum.
    eta = 112/n
    for j in range(3, 7):
        r = (min(j, b-j)-1)/2
        assert energy[j-1] <= eta * 2**-r
    joint = (group.sum(0)**2).mean()
    assert joint <= sum(np.sqrt(energy))**2
    assert joint > energy.sum()+1e-4
    print("public cuts, disjoint 4 x 112 masks, individual %.9f joint %.9f" %
          (energy.sum(), joint), "true bias %.9f" % (.125+group.sum(0).mean()))


def high():
    h, k, beta, leakage = 4097, 12, 2.**-12, 6.e-8
    m, log_cutoff = h-1, 12
    # A signed correlation beta on an actual rate-p input.
    # All cuts get the same 52-bit second moment exponent after paying for selection.
    fee = 52
    cap, dense = 0, 0
    for j in range(1,h):
        l = min(j, h-j)
        cap += max(0, (l-1)/4-(fee+k)/2)
        dense += (l+1)//2
    eps = m*2.**-fee
    assert eps == 2.**-40
    # If the cheap-mask bias reached beta/32, then even the minimum tilt
    # would cost at least z*(40-log2(e/z)) for z=beta/64=2^-18.
    z = beta/64
    assert 2*z == beta/32 and sqrt(eps) <= z and z*(40-20) > leakage
    print("rank", h, "log number of cuts", log_cutoff, "middle cap",
          ((h//2)-1)/4-(fee+k)/2, "total cap", int(cap),
          "mean over all masks %.7f vs dense %.7f" % ((beta-2*z)*cap, beta*dense))


if __name__ == "__main__":
    tilt_checks()
    bell(3, 1/3, [0, 2, 5, 7])
    bell(5, 1/5, np.arange(32))
    bell(7, 1/7, np.arange(128))
    two_way()
    public()
    high()
