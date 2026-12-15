"""Numerical and integer controls for the returned pure pair.

Python 3 + NumPy. Natural logarithms. F denotes root fidelity.
The continuous calculation uses quadrature on a log grid, separately from
the direct finite Schmidt matchings. It never allocates exponential arrays
at the large interval lengths.
"""
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, log, pi, sqrt

import numpy as np


def dyadic(r):
    """Counts at length r-1+j. Signs give the rth finite difference."""
    terms = [(j, comb(r, j)*2**j, r-1+j) for j in range(r+1)]
    laws = []
    for parity in range(2):
        law = [(l, Fraction(n, 2**l)) for j, n, l in terms if j % 2 == parity]
        assert sum(x for _, x in law) == 1
        laws.append(law)
    for t in range(r+1):
        gap = sum((-1)**a * prob*l**t for a, u in enumerate(laws) for l, prob in u)
        assert gap == (0 if t < r else Fraction((-1)**r * factorial(r), 2**(r-1)))
    return laws


def schmidt(law):
    return np.array([2.**(-l/2) for l, mass in law for _ in range(int(mass*2**l))])


def match(v, p, q):
    """Arrays p and q are amplitudes. The resource is the same on both sides."""
    x, y = [np.sort(np.outer(a, v).ravel())[::-1] for a in (p, q)]
    n = max(len(x), len(y))
    x, y = [np.pad(a, (0, n-len(a))) for a in (x, y)]
    error = np.linalg.norm(x-y)
    assert abs(error**2 - 2*(1-x@y)) < 1e-12
    return error


def finite():
    # A separate, elementary profile for direct finite-dimensional checks.
    for bits in (12, 16, 20):
        d, h = 2**bits, bits*log(2)
        a = np.arange(1, d+1)
        v = np.sin(pi*np.log(a)/h)/np.sqrt(a)
        v = np.abs(v/np.linalg.norm(v))
        values = []
        for t in (.5, .1, .01, 2.**-80, 0):
            p = np.array([t, 1-t])
            q = np.sqrt(p)
            e = match(v, [1], q)
            assert abs(e-match(v, q, [1])) < 1e-12
            values.append(h*e/pi)
        print("direct D=2^%d:" % bits, *(f"{x:.6g}" for x in values))
    assert .315 < values[1] < .326
    assert 0 < values[-2] < 1e-10 and values[-1] == 0
    # The first moment and the root mean square differ substantially.
    p = np.array([.1, .9])
    assert .325 < -p@np.log(p) < .326 and sqrt(p@(np.log(p)**2)) > .73
    for r in range(1, 5):
        p, q = map(schmidt, dyadic(r))
        u = np.arange(1, 2**12+1)
        v = np.sin(pi*np.log2(u)/12)**r/np.sqrt(u)
        v /= np.linalg.norm(v)
        err = match(v, p, q)
        print("dyadic", r, "ranks", len(p), len(q), "direct D=4096", f"{err:.8g}")
        assert err > 0
    # Tiny exhaustive comparison against all matchings, including zeros.
    v = np.sqrt([.6, .3, .1])
    a = np.kron(v, [1, 0])
    b = np.kron(v, np.sqrt([.1, .9]))
    best = min(np.linalg.norm(a-np.array(y)) for y in permutations(b))
    assert abs(best - match(v, [1], np.sqrt([.1, .9]))) < 1e-13


def profile_constant(r):
    """Norm of g^(r)/sqrt(g), g proportional to sin(pi t)^(2r) on (0,1)."""
    t = pi*(np.arange(8192)+.5)/8192
    c, s = np.cos(t), np.sin(t)
    a = {1: 2*c, 2: 4*(3*c*c-s*s), 3: 6*(20*c**3-16*s*s*c)}[r]
    value = sqrt(np.mean(a*a)*4**r/comb(2*r, r))*pi**r
    if r == 1:
        assert abs(value-2*pi) < 1e-12
    return value


def smooth(x, step, tau, causal):
    """Convolutions with discretized exponential or two-sided Laplace density."""
    z = np.exp(-step/tau)
    # Bound intermediate exponents independently of interval length.
    width = min(len(x), max(4, int(50*tau/step)))
    weights = z**np.arange(min(width, len(x)), dtype=x.dtype)

    def side(data):
        out = np.empty_like(data)
        last = 0
        for j in range(0, len(out), width):
            chunk = data[j:j+width]
            w = weights[:len(chunk)]
            out[j:j+width] = w * (np.cumsum(chunk/w) + z*last)
            last = out[j+len(chunk)-1]
        return out

    left = side(x)
    if causal:
        return (1-z)*left
    return (1-z)/(1+z)*(left+side(x[::-1])[::-1]-x)


def grid(r, bits, steps=8):
    """Estimate the continuous speed bound with both hostile tails present."""
    dt = np.longdouble(log(2))/steps
    width = bits*steps
    tau = np.sqrt(bits*log(2))
    pad = int(32*tau/dt) + 2*r*steps
    f = np.zeros(2*pad+width+1, dtype=np.longdouble)
    angle = np.arange(1, width, dtype=f.dtype) * np.arccos(f.dtype.type(-1))/width
    f[pad+1:pad+width] = np.sin(angle)**(2*r)
    den = dt*f.sum()
    f /= den
    # Every weighted shift is an integer number of grid cells.
    a, b = [sum(float(weight)*np.roll(f, k*steps) for k, weight in law)
            for law in dyadic(r)]
    u, v = [smooth(z, dt, tau, False) for z in (a, b)]
    for z in (u, v):
        assert np.min(z) > 0 and abs(dt*z.sum()-1) < 1e-11
    # Take the finite difference before smoothing to reduce cancellation.
    # Evaluate the rth difference of sin^(2r) by its Fourier multipliers
    # in the interior. Direct subtraction loses significant digits there.
    raw = a-b
    cut = slice(pad+(2*r-1)*steps, pad+width)
    k = np.arange((2*r-1)*steps, width, dtype=f.dtype)/steps
    z = np.arccos(f.dtype.type(-1))/bits
    diff = np.zeros_like(k)
    for i in range(1, r+1):
        wave = (2*i*(k-(r-1+r/2)))*z + r*z*bits/2
        diff += (-1)**i*comb(2*r, r-i)*(2*np.sin(i*z))**r*np.cos(wave)
    diff *= 2/(4**r*2**(r-1)*den)
    assert np.max(abs(diff-raw[cut])) < 1e-12/bits
    raw[cut] = diff
    j = smooth(smooth(raw, dt, tau, False), dt, 1, True)
    # Convexity of the reciprocal bounds the mean squared velocity.
    speed = sqrt(dt * np.sum(j*j*(1/u+1/v)/8))
    return speed * (bits*log(2))**r / (profile_constant(r)*(log(2)/2)**r)


def quantile_pair(bits, r, steps):
    """Quadrature for interval averages of e^(-t/2) at a modest finite D."""
    dt = np.longdouble(log(2))/steps
    width, pad = bits*steps, 96*steps
    t = np.arange(-pad, width+pad+1, dtype=np.longdouble)*dt
    g = np.zeros_like(t)
    half = width//4
    k = np.arange(1, 2*half, dtype=t.dtype)
    g[pad+half+1:pad+3*half] = np.sin(np.arccos(t.dtype.type(-1))*k/(2*half))**(2*r)
    f = smooth(g/(dt*g.sum()), dt, 1.5, False)

    def integrate(data):
        return np.r_[0, np.cumsum((data[1:]+data[:-1])*dt/2)]

    x, y = integrate(np.exp(t)*f), integrate(np.exp(t/2)*f)
    assert x[-1] > 2**bits
    # Truncate in the count coordinate, then take one interval per label.
    z = np.interp(np.arange(2**bits+1), x.astype(float), y.astype(float))
    v = np.diff(z)
    assert np.min(v) > 0 and np.max(np.diff(v)) < 2e-12
    return v/np.linalg.norm(v)


def controlled_exchange():
    # Local involutions on disjoint question sectors, both players
    # reorder their local labels in the same way.
    for r in (1, 2, 3):
        p, q = map(schmidt, dyadic(r))
        v = quantile_pair(14, r, 1024)
        u = quantile_pair(14, r, 2048)
        e = match(v, p, q)
        assert np.linalg.norm(u-v) < 2e-5
        assert abs(e - match(u, p, q)) < 2e-5
        size = max(len(p), len(q))
        n = size*len(v)
        a, b = [np.pad(np.kron(z, v), (0, n-len(z)*len(v))) for z in (p, q)]
        pi, qi = np.argsort(a), np.argsort(b)
        swap = np.empty(2*n, dtype=int)
        swap[pi], swap[n+qi] = n+qi, pi
        assert np.array_equal(swap[swap], np.arange(2*n))
        x = np.r_[a, np.zeros(n)]
        y = np.r_[np.zeros(n), b]
        direct = (x @ y[swap] + y @ x[swap])/2
        assert abs(1-direct-e**2/2) < 1e-12
        print("direct quantile exchange", r, "D=16384, bias", f"{direct:.9f}")


def continuous():
    # Intervals in the model density. These lengths are not qubit counts.
    for r in range(1, 4):
        values = [grid(r, b, 2) for b in (128, 512, 2048, 8192, 32768, 262144)]
        second = grid(r, 262144, 3)
        assert abs(values[-1]-second) < .001
        assert all(0 < x < y for x, y in zip(values, values[1:]))
        assert .92 < values[-1] < 1.02
        print("continuous speed / leading trial term", r,
              *(f"{x:.6f}" for x in values), "refined", f"{second:.6f}")


if __name__ == "__main__":
    for n in range(1, 33):
        dyadic(n)
    finite()
    controlled_exchange()
    continuous()
