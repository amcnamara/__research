"""Coherent direction releases versus storing each neighbor word."""

from math import comb, sqrt

import numpy as np

from growing_raw_partner_records_on_the_signed_sat_walk import initial, update
from which_record_survives_a_second_signed_sat_walk import (
    COLD, HOT, PAY, directions, loaded, problem, sectors,
)


def channel(p, h, t, state, unload):
    new = np.zeros_like(state)
    clean = 0.
    for k, block in enumerate(state):
        a, b, c = loaded(p, np.eye(4), h, k, t)
        direct, rest = directions(p, h, k, a, b, c)
        tiles = np.hstack([c, rest]) if unload else direct
        m = tiles.reshape(4, -1, 4)
        new[k] = np.einsum('itj,jk,ltk->il', m, block, m)
        clean += np.trace(c@block@c.T).real
    assert abs(np.trace(new.sum(axis=0))-1) < 1e-9
    return new, clean


def literal(p, h, t, rho, unload):
    n = 4 << h
    x = np.arange(n)
    y = x[:, None] ^ [0, 1, 2, *(3^(4 << j) for j in range(h))]
    d = np.sqrt(p[x[:, None] % 4, y % 4]/np.array([1]*3+[h]*h))
    arc = d[:, :, None]*np.eye(n)[:, None, :]
    for _ in range(t):
        step = 2*d[:, :, None]*np.einsum('ij,ijk->ik', d, arc)[:, None, :]-arc
        arc = step[y, np.arange(h+3)]
    c = np.einsum('ij,ijk->ik', d, arc)
    if unload:
        d[:, 0] += 1
        v = d/np.linalg.norm(d, axis=1)[:, None]
        arc = 2*v[:, :, None]*np.einsum('ij,ijk->ik', v, arc)[:, None, :]-arc
        assert np.max(abs(c-arc[:, 0])) < 1e-11
    return sum(z@rho@z.T for z in arc.transpose(1, 0, 2)), np.trace(c@rho@c.T)


def check(h, damage, phase, unload):
    rho = initial(h, damage, phase)[0]
    mu, _, angle = problem(h, damage, HOT)
    raw = np.tile(angle*np.sqrt(mu/2**h), 2**h)
    full = np.outer(raw, raw.conj()) if phase else np.diag(abs(raw)**2)
    walsh = np.ones((1, 1))
    for _ in range(h):
        walsh = np.kron(walsh, np.array([[1., 1.], [1., -1.]])/sqrt(2))
    w = np.kron(walsh, np.eye(4))
    for j, t in enumerate((1, 3, 8, 12, 9, 4, 27, 3)):
        p = problem(h, damage, (HOT, COLD)[j % 2])[1]
        rho, c = channel(p, h, t, rho, unload)
        full, b = literal(p, h, t, full, unload)
        assert abs(c-b) < 1e-11
        actual = w@full@w.T
        expected = np.zeros_like(actual, dtype=complex)
        for k in range(2**h):
            sector = slice(4*k, 4*k+4)
            expected[sector, sector] = rho[k.bit_count()]/comb(h, k.bit_count())
        assert np.max(abs(actual-expected)) < 1e-11
        if phase:
            trace0 = np.trace(actual[:4, :4])
            lost = w@np.diag(np.diag(full))@w.T
            assert abs(trace0-1)+abs(np.trace(lost[:4, :4])-2.**(-h)) < 1e-11
            if h == 3:
                assert np.linalg.eigvalsh((h+3)*lost-actual)[0] < -0.05


def compare(h, damage, phase, length=32):
    raw, mult = initial(h, damage, phase)
    moves = raw.copy()
    uncomputed = raw.copy()
    measured = raw.copy()
    classical = problem(h, damage, HOT)[0]
    for j in range(1, length+1):
        weight, t = (HOT, 9) if j % 2 else (COLD, 14)
        p = problem(h, damage, weight)[1]
        raw = update(h, p, t, raw, mult)
        moves, _ = channel(p, h, t, moves, False)
        uncomputed, flag = channel(p, h, t, uncomputed, True)
        measured, _ = channel(p, h, t, measured, False)
        measured = mult[:, None, None]*np.diag(np.diag(measured.sum(axis=0)))
        classical = classical@np.linalg.matrix_power(p, t)
        if j in (1, 3, 8, 32):
            rates = []
            for state in (moves, uncomputed, raw, measured):
                x = np.diag(state.sum(axis=0)).real
                rates.append(x/x.sum())
            rates.append(classical)
            pay = PAY if h == 59 else np.eye(4)[0]
            hit = np.array([r@pay for r in rates])
            if h == 59:
                assert np.max(abs(hit-0.4731877868)) < 1e-10
            print(h, damage, int(phase), j, 'first sector, clean probability, price',
                  *(round(r[0], 9) for r in rates), round(flag, 9),
                  *(round(z, 9) for z in hit))


if __name__ == '__main__':
    for h, damage in ((1, None), (2, 31), (3, 0)):
        for phase in (True, False):
            for unload in (False, True):
                check(h, damage, phase, unload)
    print('96 full density records with their return flags')
    for decorated in (False, True):
        assert np.array_equal(PAY, sectors(decorated))
    print('order: direction, reflection, partner, site measurement, classical')
    for phase in (True, False):
        for h, damage in ((1, None), (59, 0), (59, 31)):
            compare(h, damage, phase)
