"""A forward return after several signed probes of one fixed permutation.

Tiny tests retain every slot. The three general pair classes are checked
against those vectors before using them on the growing family.
"""
from itertools import permutations, product
from math import sqrt

import numpy as np

from searching_one_permutation_with_no_spare_labels_or_marked_image import (
    File, Forward, Oracle, columns, seed, norm, close,
)


def swap(p, j, a):
    t = list(p)
    t[j], t[a] = t[a], t[j]
    return tuple(t)


def tensor(x, n):
    z = np.ones(1, dtype=complex)
    for _ in range(n):
        z = np.kron(z, x)
    return z


def direct(f, p, j, k):
    d = len(p)
    F = Forward(f, j, np.eye(d)[:, p])
    _, flags, images = columns(F)
    # Reading columns is a classical simulation of one signed probe.
    m = np.array(images)/sqrt(d)
    keep = m * (1 - np.asarray(flags))[:, None]
    good = m - keep
    no = tensor(keep.ravel(), k).reshape(d, d, -1)
    terms, loss = [], 0.
    # Each input and output together form a slot. Keep the true
    # position record up to the change to its uniform basis.
    for bits in product(range(2), repeat=k):
        if sum(bits) == 0:
            continue
        z = np.ones(1, dtype=complex)
        for b in bits:
            z = np.kron(z, (good if b else keep).ravel())
        if sum(bits) > 1:
            loss += norm(z)
            continue
        first = bits.index(1)
        z = np.moveaxis(z.reshape((d*d,)*k), first, 0).reshape(d, d, -1)
        if terms:
            close(z, terms[0])
        terms.append(z)
    yes = sum(terms)/sqrt(k)
    close(loss + norm(no) + norm(yes), 1.)
    if j is not None:
        close(norm(yes), k/d*(1-1/d)**(k-1))
        close(F.final(np.eye(d)[j]), 1.)  # explicit equality gate
    active, bypass = (no+yes)/sqrt(2), (no-yes)/sqrt(2)
    # The active branch uses the negative relative eigenvector.
    w = seed(f.k)
    clear = Oracle(f, 1, None).forward(w[:, None]).ravel()
    matrix = []
    for x in np.eye(d):
        returned = F.ask(np.outer(w, x))
        col = clear.conj() @ returned
        close(returned, np.outer(clear, col))
        matrix.append(col)
    after = (np.array(matrix).T@active.reshape(d, -1)).reshape(active.shape)
    close(after[np.eye(d) == 0], 0.)
    close(norm(after) + norm(bypass) + loss, 1.)
    if j is not None:
        # One fresh signed call on the bypass, discarding its garbage.
        mass = sum(F.final(v) for v in bypass.reshape(d, -1).T if norm(v))
        close(mass, k/(2*d)*(1-1/d)**(k-1))
    return active, bypass, after


def overlap(u, v):
    return float(np.vdot(u, v).real)


def signed(d, k, full):
    count = 0
    for sign in range(2):
        f = File(1, sign)
        cache = {}
        def query(p, j):
            if (p, j) not in cache:
                cache[p, j] = direct(f, p, j, k)
            return cache[p, j]
        for center in permutations(range(d)) if full else [tuple(reversed(range(d)))]:
            for j in range(d):
                pairs = [swap(center, j, a) for a in range(d)]
                z = [query(p, j)[0][j] for p in pairs]
                q = 1-1/d
                close(norm(sum(z)/d), k/(2*d*d)*q**(k-1))
                for p, r in product(pairs, repeat=2):
                    x, w, out = query(p, j)
                    y, u, empty = query(r, None)
                    g = sum(p[i] == r[i] and i != j for i in range(d))/d
                    e = int(p[j] == r[j])
                    before = overlap(y, x) + overlap(u, w)
                    after = overlap(empty, out) + overlap(u, w)
                    close(before, g**k)
                    close(overlap(u, w), .5*(g-e*sqrt(k)/d)*g**(k-1))
                    close(overlap(empty, out), .5*(q-sqrt(k)/d)*g**(k-1))
                    close(1-after, sum((1-g)*g**t for t in range(k))
                          + .5*g**(k-1)*((1+e)*sqrt(k)/d-(q-g)))
                    count += 1
    print("signed ordered swaps", d, k, count)
    return count

def schedule(d, k):
    q = 1-1/d
    earlier, step, term = 0., 0., 0.
    for n, matches, e in ((d, d-1, 1), (2*d-2, d-2, 0),
                          ((d-1)*(d-2), d-3, 0)):
        g = matches/d
        cost = .5*g**(k-1)*((1+e)*sqrt(k)/d-(q-g))
        if k >= 16 and 4*k <= d:
            assert sqrt(k)/(16*d) <= cost <= sqrt(k)/d
        earlier += n*(1-g**k)/d**2
        step += n*cost/d**2
        term += n*.5*g**(k-1)*sqrt(k)/d**3
    assert earlier <= 3*k/d + 1.e-13
    assert step <= sqrt(k)/d + 1.e-13
    projected = k/(2*d*d)*q**(k-1)
    assert projected <= 1/d
    return earlier, step, term, projected


if __name__ == "__main__":
    count = sum(signed(d, k, full) for d, k, full in
                ((4, 1, True), (4, 2, True), (4, 3, True), (8, 2, False)))
    assert count == 10240
    for m in range(4, 41, 2):
        d = 1 << m
        for k in (1 << (m//2), d//4):
            init, delta, hit, prob = schedule(d, k)
            if m in (4, 8, 16, 32, 40):
                print(d, k, "prior, scaled drop, return, projected",
                      init, d*delta, d*hit, d*prob)
