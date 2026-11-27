"""Exact Fourier support, replica concentration, and homogeneous cloud controls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def parity(x):
    return x.bit_count() % 2


def xor_sum(columns, bits):
    out = 0
    for i, col in enumerate(columns):
        if bits >> i & 1:
            out ^= col
    return out


def left_atoms(columns, nleft, amplitudes, correction):
    fibers = defaultdict(list)
    mask = (1 << nleft) - 1
    for z, amplitude in amplitudes.items():
        sites = xor_sum(columns, z)
        left, right = sites & mask, sites >> nleft
        fibers[right, z ^ correction(left, right)].append((left, amplitude))
    norm = sum(a*a + b*b for a,b in amplitudes.values())
    atoms = []
    for word in range(1 << nleft):
        value = 0
        for group in fibers.values():
            real = imag = 0
            for left, (a,b) in group:
                sign = (-1) ** parity(left & word)
                real += sign * a
                imag += sign * b
            value += real*real + imag*imag
        atoms.append(Fraction(value, norm << nleft))
    assert sum(atoms) == 1
    return atoms


def fourier_checks():
    # A single right triangle, with three more edges sharing endpoint pairs.
    right = [3, 6, 5, 3, 6, 5]
    colors = [0, 1, 2, 1, 2, 0]
    cols = [(1 << i) | (r << 3) for i, r in zip(colors, right)]
    count = 0
    for seed in range(8):
        amplitudes = {z: (1 + ((37*z+seed) % 13), ((z^seed)**2 % 17)-8) for z in range(64)}
        for b in range(4):
            def correction(left, boundary):
                nonlinear = (left*left + seed*left + boundary*left) % 19
                message = nonlinear % (1 << b)
                return (message*11 + 3*boundary + seed) % 64
            atoms = left_atoms(cols, 3, amplitudes, correction)
            assert max(atoms) <= Fraction(1 << b, 8)
            if b == 0:
                assert set(atoms) == {Fraction(1, 8)}
            count += len(atoms)
    return count


def clone_scores():
    # Four sign patterns per old scope give exactly v=e/4 on every base word.
    base = [(0,0,1,1), (1,1,2,-1), (0,0,2,-1)]
    tests = 0
    for word in product((-1,1), repeat=10):
        groups = [word[2*i:2*i+2] for i in range(5)]
        means = [Fraction(sum(cloud),2) for cloud in groups]
        aggregate = parity_sum = failed = total = 0
        for i,j,k,target in base:
            aggregate += abs(means[i])
            for a,y,z in product(groups[i],groups[2+j],groups[2+k]):
                for t,g in product((-1,1),repeat=2):
                    h = -target*t*g
                    failed += (t*a, g*y, h*z).count(-1) == 2
                    parity_sum += target*a*y*z
                    total += 1
        correlation = Fraction(parity_sum,total)
        assert correlation == sum(t*means[i]*means[2+j]*means[2+k] for i,j,k,t in base)/3
        assert abs(correlation) <= aggregate/3
        assert Fraction(failed,3*total) == (1-correlation)/8
        tests += 1
    return tests


def binary_kernel(rows, n):
    pivots = {}
    for row in rows:
        while row:
            col = row.bit_length()-1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    basis = []
    for free in sorted(set(range(n))-pivots.keys()):
        word = 1 << free
        for col, row in sorted(pivots.items()):
            word |= parity(row & word) << col
        basis.append(word)
    return basis


def cloud_kernel():
    # The last positions in two clouds coincide. In the other positions
    # those first two coordinates are independent, as is the third throughout.
    q = 17
    pairs = [(i,j) for i in range(q-1) for j in range(q-1)] + [(q-1,q-1)]*(q-1)
    # Conditional independence given the common last-position indicator makes
    # this covariance the worst three-set box discrepancy.
    assert Fraction(q-1,q*q) < Fraction(1,16)
    rows = [(1<<i) | (1<<(q+j)) | (1<<(2*q+k)) for i,j in pairs for k in range(q)]
    basis = binary_kernel(rows, 3*q)
    assert len(basis) == 3
    words = [xor_sum(basis, bits) for bits in range(1<<len(basis))]
    sizes = []
    for c in range(3):
        offsets = list(range(c*q, (c+1)*q))
        labels = Counter(tuple((w>>i)&1 for w in words) for i in offsets)
        majority = tuple(int(sum((w>>i)&1 for i in offsets) > q//2) for w in words)
        assert all(majority[a^b] == majority[a]^majority[b] for a in range(8) for b in range(8))
        sizes.append(labels[majority])
    assert sizes == [16,16,17]
    return len(rows), sizes


def sharp_agreement():
    nleft = 5
    # A common right pair allows each even left difference to be written as
    # the sum of the two corresponding block incidences.
    cols = [(1<<j) | (3<<nleft) for j in range(nleft)]
    basis = [1 | (1<<j) for j in range(1,nleft)]
    for b in range(nleft):
        amps = {xor_sum(basis[:b], t): (1,0) for t in range(1<<b)}
        dist = left_atoms(cols,nleft,amps,lambda s,r: xor_sum(basis[:b], s>>1))
        assert dist[0] + dist[-1] == Fraction(1<<b, 1<<(nleft-1))
    return nleft


if __name__ == '__main__':
    print('Exact left atoms, replica score checks:', fourier_checks(), clone_scores())
    print('Lifted rows, majority class sizes:', cloud_kernel())
    print('Sharp syndrome capacities:', sharp_agreement())
