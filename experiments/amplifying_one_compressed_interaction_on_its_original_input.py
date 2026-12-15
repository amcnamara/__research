"""A two-message interaction, its averaged block and the amplified vector.

Run with Python 3 and NumPy. The test uses exact joint reflections in the
amplification circuit. It does not assume access to the purification or use
it in any gate. The finite communication approximation to a reflection is a
separate step in the proof.
"""
from math import asin, cos, log, log2, pi, sin, sqrt, tanh
import numpy as np


def fourier(freq, width):
    # Transform of pi sin^2(Lt) / (N sinh^2(pi t)).
    def h(x):
        return x / tanh(x / 2) if x else 2.

    return ((h(freq + 2*width) + h(freq - 2*width)) / 2 - h(freq)) / (
        2 * (width / tanh(width) - 1))


def check_integrals(width, frequencies):
    t = (np.arange(24000) + .5) * .0005
    kernel = pi * (np.sin(width*t) / np.sinh(pi*t))**2 / (width / tanh(width) - 1)
    for f in frequencies:
        assert abs(np.sum(np.cos(f*t) * kernel)*.001 - fourier(f, width)) < 3e-13


def dilation(x):
    """A local unitary with x in its output by input corner."""
    u, s, vh = np.linalg.svd(x, full_matrices=True)
    assert s[0] <= 1 + 1e-13
    r = np.sqrt(np.maximum(0., 1-s**2))
    p = vh.conj().T @ np.diag(r) @ vh
    q = u @ np.diag(np.r_[r, np.ones(len(u) - len(s))]) @ u.conj().T
    op = np.block([[p, -x.conj().T], [x, q]])
    assert np.linalg.norm(op.conj().T @ op - np.eye(len(op))) < 2e-14
    return op


def trial(width, calls, left, right, singular=False):
    """Send A to the right then B to the left, embed the new left qubit."""
    assert calls % 2 == 1 and calls >= 5
    bell = np.eye(4).reshape(-1, 1) / 2
    i2 = np.eye(2)
    paulis = [i2, np.array([[0, 1], [1, 0]]),
              np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    embed = np.array([[1, 0], [0, .6], [0, .8j]])
    swap = np.eye(4)[[0, 2, 1, 3]]
    target = np.kron(embed, i2) @ swap
    assert np.linalg.norm(target.conj().T @ target - np.eye(4)) < 2e-14
    rho = np.kron(left, right)
    psi = np.diag(np.sqrt(rho))  # columns are the untouched reference
    if singular:
        # Test zero and unit singular values along with an intermediate one.
        da, db = np.diag([1., 0.]), np.diag([1., .64])
    else:
        freqs = [-2*log(x) for x in left + right]
        check_integrals(width, [0., 2*width, *freqs])
        da, db = (np.diag([fourier(-2*log(x), width) for x in p])
                  for p in (left, right))
    floats = np.diag(np.kron(da, db))
    assert min(floats) > -1e-13 and max(floats) <= 1+1e-13
    floats = floats.clip(0, 1)
    approx = target @ np.diag(floats)
    real_loss = 1 - np.vdot(target @ psi, approx @ psi).real
    cost = -sum(x*log2(x) for x in left + right)
    if not singular:
        y = 1 / (sqrt(3)*width)
        a = 2*pi*(1+width**2*y**2) / ((width/tanh(width)-1)*sin(2*pi*y))
        assert 2*real_loss <= 4*log(2)*cost*a*a*np.tan(pi*y)/pi + 2e-12

    theta = pi / (2*calls)
    scale = sin(theta)
    # The coherent average of four local products gives scale * approx.
    # Each of the two pads has disjoint input and output subspaces.
    xs = [2*scale*embed @ p @ da for p in paulis]
    ys = [p @ db for p in paulis]
    din = np.kron(bell, np.kron(np.eye(5)[:, :2], np.eye(4)[:, :2]))
    dout = np.kron(bell, np.kron(np.eye(5)[:, 2:], np.eye(4)[:, 2:]))
    unit = np.array([np.kron(dilation(x), dilation(y)) for x in xs for y in ys])

    def act(z, inverse=False):
        matrices = unit.conj().transpose(0, 2, 1) if inverse else unit
        return (matrices @ z.reshape(16, 20, -1)).reshape(z.shape)

    def reflect(embedding, z):
        return z - 2 * embedding @ (embedding.conj().T @ z)

    assert np.linalg.norm(dout.conj().T @ act(din) - scale*approx) < 1e-13
    out = act(din)
    for _ in range((calls-1)//2):
        out = -act(reflect(din, act(reflect(dout, out), True)))
    assert np.linalg.norm(out.conj().T @ out - np.eye(4)) < 2e-12
    achieved = np.array([sin(calls*asin(scale*x)) for x in floats])
    assert min(achieved-floats) >= -1e-13
    assert np.linalg.norm(dout.conj().T @ out - target @ np.diag(achieved)) < 2e-12
    residual = np.linalg.norm(out @ psi - dout @ approx @ psi)**2
    assert residual <= 1 - np.linalg.norm(approx @ psi)**2 + 2e-12
    full_error = np.linalg.norm(out @ psi - dout @ target @ psi)
    assert full_error**2 <= 8*real_loss + 2e-12
    # Residual includes all branches outside the good block.
    if not singular:
        assert full_error > np.linalg.norm((dout.conj().T @ out - target) @ psi)
    return full_error, real_loss


def check_small_angles():
    n = 0
    for calls in (3, 5, 9, 31, 101, 1001):
        theta = pi/(2*calls)
        for i in range(4097):
            z = i/4096
            a = calls*asin(z*sin(theta))
            assert (sin(a)-z)**2 + cos(a)**2 <= 1-z*z+1e-13
            n += 1
    return n


if __name__ == "__main__":
    print("angle checks", check_small_angles())
    for singular in (False, True):
        for width in ((4, 8, 12, 32) if not singular else (4,)):
            errors = []
            for calls in (5, 9, 31):
                for p, q in ((.5, .5), (.875, .625), (.999, .9375)):
                    err, loss = trial(width, calls, [p, 1-p], [q, 1-q], singular)
                    errors.append(err)
            print("singular" if singular else "two sends", width, len(errors),
                  "amplitude error range", "%.10g" % min(errors), "%.10g" % max(errors))
