"""Retain the complete partner word at every release of a signed walk."""

from math import comb, sqrt

import numpy as np

from which_record_survives_a_second_signed_sat_walk import (
    HOT, COLD, PAY, SITE, problem, loaded, sectors,
)


def initial(h, damage, phase=True):
    mass, _, angle = problem(h, damage, HOT)
    mult = np.array([comb(h, j)*2.**(-h) for j in range(h+1)])
    if phase:
        v = angle*np.sqrt(mass)
        rho = np.zeros((h+1, 4, 4), complex)
        rho[0] = np.outer(v, v.conj())
    else:
        rho = mult[:, None, None] * np.diag(mass)
    return rho.astype(complex), mult


def update(h, p, t, rho, mult):
    # Average over outgoing characters of fixed weight. Only four coefficient
    # matrices are needed, even when all incoming characters are present.
    scale = np.ones((4, 4))
    scale[SITE, SITE^3] = sqrt(h)
    left = (scale*np.sqrt(p))[:, :, None]
    c0, c1, c2, var = np.zeros((4, 4, 4), complex)

    def product(x, y):
        return x.reshape(4, -1) @ y.reshape(4, -1).conj().T

    for k, block in enumerate(rho):
        e, v = np.linalg.eigh(block)
        assert e.min() > -1e-12
        vectors = v*np.sqrt(np.maximum(e, 0.))
        a, b, _ = loaded(p, vectors, h, k, t)
        l = left*a[:, None, :]
        r = left.transpose(1, 0, 2)*b[None, :, :]
        x = l+r
        y = np.zeros_like(x)
        z = np.zeros_like(x)
        pair = (SITE, SITE^3)
        x[pair] = 0
        g = 1-2*k/h
        y[pair] = g*l[pair]+r[pair]
        z[pair] = l[pair]
        c0 += product(x, x)
        c1 += product(x, y)+product(y, x)
        c2 += product(y, y)
        if h > 1:
            var += (1-g*g)/(h-1)*product(z, z)
    f = (1-2*np.arange(h+1)/h)[:, None, None]
    out = mult[:, None, None]*(c0+f*c1+f*f*c2+(1-f*f)*var)
    assert abs(np.trace(out.sum(axis=0))-1) < 2e-10
    return out


def direct(p, h, t, rho):
    # Here rho uses raw words rather than Fourier characters.
    bits = np.arange(4<<h)
    s = bits % 4
    y = bits[:, None]^np.array([0, 1, 2]+[3^(4<<i) for i in range(h)])
    root = np.sqrt(p[s[:, None], y % 4]/np.array([1, 1, 1]+[h]*h))[:, :, None]
    arc = root*np.eye(len(bits))[:, None, :]
    for _ in range(t):
        arc = (2*root*(root*arc).sum(axis=1, keepdims=True)-arc)[y, np.arange(h+3)]
    partners = np.zeros((len(bits),)*3)
    partners[bits[:, None], y] = arc
    # Kraus index is the partner at its actual printed position.
    return sum(m@rho@m.T for m in partners.transpose(1, 0, 2))


def tiny(h, damage, phase):
    rho, mult = initial(h, damage, phase)
    mass, _, angle = problem(h, damage, HOT)
    v = np.tile(angle*np.sqrt(mass/2**h), 2**h)
    full = np.outer(v, v.conj()) if phase else np.diag(abs(v)**2)
    walsh = np.ones((1, 1))
    for _ in range(h):
        walsh = np.kron(walsh, np.array([[1., 1.], [1., -1.]])/sqrt(2))
    w = np.kron(walsh, np.eye(4))
    for j, t in enumerate((1, 3, 8, 12, 9, 4, 27, 3)):
        p = problem(h, damage, (HOT, COLD)[j % 2])[1]
        rho = update(h, p, t, rho, mult)
        full = direct(p, h, t, full)
        transformed = w@full@w.T
        expected = np.zeros_like(transformed, dtype=complex)
        for k in range(2**h):
            sector = slice(4*k, 4*k+4)
            expected[sector, sector] = rho[k.bit_count()]/comb(h, k.bit_count())
        assert np.max(abs(transformed-expected)) < 2e-12
        measured = w@np.diag(np.diag(full))@w.T
        assert np.linalg.eigvalsh((h+3)*measured-transformed).min() > -1e-12


def schedule(h, damage, phase, length=32):
    rho, mult = initial(h, damage, phase)
    classical = problem(h, damage, HOT)[0]
    for j in range(1, length+1):
        w = (COLD, HOT)[j % 2]
        p = problem(h, damage, w)[1]
        t = 9 if j % 2 else 14
        rho = update(h, p, t, rho, mult)
        classical = classical@np.linalg.matrix_power(p, t)
        if j in (1, 2, 8, 32):
            marg = np.diag(rho.sum(axis=0)).real
            hit = (marg@PAY)/marg.sum()
            assert PAY.min()-1e-15 <= hit <= PAY.max()+1e-15
            print('stages,damage,phase', j, damage, phase, 'sector vs classical, hit',
                  *(round(x, 10) for x in (marg[0], classical[0], hit)))


def main():
    for h, d in ((1, None), (2, 31), (3, 0)):
        for phase in (False, True):
            tiny(h, d, phase)
    print('full density and diagonal domination through eight releases', 48)
    for decorated in (False, True):
        assert np.array_equal(PAY, sectors(decorated))
    for d in (0, 31):
        for phase in (False, True):
            schedule(59, d, phase)


if __name__ == '__main__':
    main()
