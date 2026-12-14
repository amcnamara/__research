"""One fresh linear challenge. Check the masked cut and the actual output."""
from fractions import Fraction
from math import sqrt

import numpy as np
from sidon_interfaces import multiply


def cubes(bits):
    poly = {3: 11, 5: 37, 7: 131, 9: 529}[bits]
    q = 1 << bits
    cube = np.array([multiply(x, multiply(x, x, bits, poly), bits, poly)
                     for x in range(q)])
    assert len(set(cube)) == q
    for u in range(1, q):
        assert np.bincount(cube ^ cube[np.arange(q) ^ u]).max() == 2
    return cube


def signs(q):
    return np.array([[(-1)**((i & j).bit_count()) for j in range(q)]
                     for i in range(q)])


def rectangles(bits):
    q = 1 << bits
    x = np.arange(q)
    f = 1 + (x[:, None] + 3*x[None, :] + x[:, None]*x[None, :]) % 7
    assert np.linalg.matrix_rank(f) == 7
    C = signs(q)[:, cubes(bits)[x[:, None] ^ x[None, :]]]
    M = C*f
    S = M @ M.transpose(0, 2, 1)
    left = (S*S).sum()
    right = 0
    for a in x:
        for b in x:
            for c in x:
                delta = a ^ c
                rest = (f[a]@f[c] if not delta else
                        f[a, b]*f[c, b] + f[a, b ^ delta]*f[c, b ^ delta])
                right += f[a, b]*f[c, b]*rest
    assert left == q*right
    print("masked fourth", bits, right)
    return C, f/7


def observables(rng, q):
    z = rng.normal(size=(q, q, 3))
    z /= np.linalg.norm(z, axis=-1)[:, :, None]
    a, b, c = z.transpose(2, 0, 1)
    return np.array([[a, b-1j*c], [b+1j*c, -a]]).transpose(2, 3, 0, 1)


def cut():
    # Permit a joint strategy on each half, even though the theorem's
    # late strategy needs just single-site measurements. All masks tested.
    signs, filter_mass = rectangles(3)
    q = len(signs)
    rng = np.random.default_rng(31872)
    L, R = observables(rng, q), observables(rng, q)
    product = np.einsum("ars,arik,asjl->arsijkl", signs, L, R)
    product = product.reshape(q, q, q, 4, 4)
    challenge = product.mean(axis=0)
    assert np.max(abs(challenge-challenge.conj().swapaxes(-1, -2))) < 1e-12
    # The square keeps all incompatible challenge pairs in the right order.
    square = np.einsum("arsij,brsjk->rsik", product, product)/q**2
    assert np.max(abs(square-challenge@challenge)) < 1e-12

    def frame():
        z = rng.normal(size=(2*q, 4))+1j*rng.normal(size=(2*q, 4))
        return np.linalg.qr(z)[0]

    def block(t):
        return t.reshape(q, 2, q, 2).transpose(0, 2, 1, 3).reshape(q, q, 4)

    def score(y):
        return np.einsum("rsi,rsij,rsj->rs", y.conj(), challenge, y).real

    left, right = frame(), frame()
    coeff = np.array([12., 4., 2., 1.])
    coeff /= np.linalg.norm(coeff)
    word = block((left*coeff)@right.T)
    p = (filter_mass*(abs(word)**2).sum(axis=-1)).sum()
    signed_filter = filter_mass*np.sign(score(word))
    original = (signed_filter*score(word)).sum()
    for r in range(1, 5):
        good = block((left[:, :r]*coeff[:r])@right[:, :r].T)
        S = coeff[:r].sum()

        def mass(basis):
            return ((abs(basis[:, :r])**2 @ coeff[:r])/S).reshape(q, 2).sum(axis=1)

        alpha, beta = mass(left), mass(right)
        eps = max(alpha.max(), beta.max())
        constraints = []
        for weight in (signed_filter, filter_mass):
            mat = signs*(np.sqrt(np.outer(alpha, beta))*weight)
            op = np.linalg.svd(mat, compute_uv=False)[:, 0].mean()
            rect = (np.linalg.norm(mat@mat.transpose(0, 2, 1), axis=(1, 2))**2).mean()
            assert op**4 <= rect+1e-11 <= 3*eps+2e-11
            constraints.append(S*S*op)
        scored = (signed_filter*score(good)).sum()
        charged = (filter_mass*np.einsum("rsi,rsij,rsj->rs",
                                         good.conj(), square, good).real).sum()
        assert abs(scored) <= constraints[0]+1e-11
        assert 0 <= charged <= constraints[1]+1e-11
        tail = coeff[r:]@coeff[r:]
        residue = (signed_filter*score(word-good)).sum()
        assert abs(residue) <= tail+1e-11
        assert original <= tail+2*sqrt(p*charged)+abs(scored)+1e-11
        print("two halves", r, "p, weighted bias, square, tail",
              *(round(t, 9) for t in (p, original, charged, tail)))


def bell(bits):
    # Keep every input and every mask. No measurement of the whole Bell word.
    cube = cubes(bits)
    q = 1 << bits
    half = (bits+1)//2
    d = 1 << half
    H = signs(d)
    u = cube % d
    v = cube >> half
    i = np.arange(d)
    j = i[None, :] ^ u[:, None]
    amplitudes = H[v]
    # Overlaps with 1/sqrt(d) normalized Bell vectors, in integer numerators.
    erased = 0
    for a in range(q):
        zx = a % d
        xx = a >> half
        # Left P^T, right P. Multiplication by i^weight makes P Hermitian.
        left_phase = H[zx, i ^ xx]
        right_phase = H[zx, j]
        both = (-1)**((zx & xx).bit_count())*left_phase*right_phase
        assert np.array_equal(j ^ xx, u[:, None] ^ (i ^ xx)[None, :])
        measured = (both*amplitudes*amplitudes[:, i ^ xx]).sum(axis=1)
        desired = np.array([(-1)**((int(y) & a).bit_count()) for y in cube])
        assert np.array_equal(measured, d*desired)
        if xx == 0:  # only unchanged pairs contribute to the dephased trace
            erased += int((both.sum(axis=1)*desired).sum())
    assert erased == d*d*q
    # If a fair recorded guess is allowed to affect retention after seeing
    # the mask, exactly one guess survives on each (input,mask).
    want = signs(q)[:, cube]
    accepted = (want[:, :, None] == np.array([-1, 1]))
    assert np.all(accepted.sum(axis=2) == 1)
    assert (accepted*np.array([-1, 1])*want[:, :, None]).sum() == q*q
    # Simultaneous XOR leaves an arbitrary linear shift from internal sites.
    # All linear maps at width three. The larger trials are direct controls.
    rng = np.random.default_rng(bits)
    sources = range(512) if bits == 3 else rng.integers(0, 2**min(61, bits**2), 128)
    worst = 0
    x = np.arange(q)
    for seed in sources:
        L = np.zeros(q, dtype=int)
        for side in range(bits):
            L ^= (x >> side & 1) * (int(seed) >> (side*bits) & (q-1))
        fiber = np.bincount(cube ^ L, minlength=q)
        assert fiber @ fiber <= 3*q-2
        worst = max(worst, int(fiber @ fiber))
    # Pure and flagged spectra at every cut between the Bell halves.
    weights = []
    beta_p = 1/90
    for count in range(bits+1):
        rows = d*(1 << count)
        T = np.zeros((rows, q*d*d//rows))
        r = (x[:, None] % (1 << count))*d + i[None, :]
        c = (x[:, None] >> count)*d + j
        T[r, c] = amplitudes/sqrt(q*d)
        values = np.linalg.svd(T, compute_uv=False)**2
        assert abs(values.sum()-1) < 1e-11
        weights.append(1-values[0])
        tagged = np.r_[1-beta_p, beta_p*values]
        assert abs(1-tagged.max()-beta_p) < 1e-11
    print("Bell", bits, "pairs", q*q, "dephased", erased/(q*q*d),
          "shift tests", len(sources), "worst collisions", worst,
          "pure tail %.8f" % sum(weights), "tagged %.8f" % ((bits+1)*beta_p),
          "simultaneous upper %.8f" % sqrt(3*d/q))


def price():
    m, bits, inv = 4099, 4097, 36
    assert m*m*inv < 2**30 and 3*2**120 <= 2**122
    assert m*(m+1)//2 <= 2**26
    beta = Fraction(2, 5)
    assert beta >= Fraction(1, 4)
    lower = beta*(bits-2-26-244-1) - 2 - Fraction(1, m)
    assert lower > 1527
    print("normalized floor", float(lower), "tagged", float(beta*(m-1)))


if __name__ == "__main__":
    cut()
    rectangles(5)
    for bits in (3, 5, 7, 9):
        bell(bits)
    price()
