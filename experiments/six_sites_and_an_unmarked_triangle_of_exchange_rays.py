"""Three exchange rays on an unequal mixture, no tag qubits.

The mask fixes a six-site word. Use the original input pad, endpoint
record and perfect product condition. Python 3 with NumPy.
"""
from itertools import combinations
from math import log2

import numpy as np


def multiply(x, y):
    acc = 0
    while y:
        if y & 1:
            acc ^= x
        x <<= 1
        if x & 128:
            x ^= 137
        y >>= 1
    return acc


def entropy(a):
    p = np.linalg.eigvalsh(a)
    assert min(p) >= -1.e-14 and abs(sum(p)-1) < 1.e-14
    return -sum(x*log2(x) for x in p if x > 1.e-14)


def triangle():
    swap = np.eye(9).reshape(3, 3, 3, 3).transpose(1, 0, 2, 3).reshape(9, 9)
    laws = {}
    weights = [14, 1, 1]
    for sign in (1, -1):
        rho = np.zeros((9, 9), dtype=np.int64)
        for weight, (i, j) in zip(weights, combinations(range(3), 2)):
            v = np.zeros(9, dtype=np.int64)
            v[3*i+j], v[3*j+i] = 1, sign
            rho += weight*np.outer(v, v)
        assert rho.trace() == 32 and np.linalg.matrix_rank(rho) == 3
        assert np.array_equal(swap@rho, sign*rho)
        for i in (0, 1):
            marg = rho.reshape((3,)*4).trace(axis1=i, axis2=i+2)
            assert np.array_equal(marg, np.diag([15, 15, 2]))
        laws[sign] = rho
    mixed = (laws[1]+laws[-1])/64
    cost = entropy(mixed)/2
    assert abs(cost-(1+entropy(np.diag(weights)/16))/2) < 1.e-13
    return laws, swap, cost


def main():
    x, orbit = 1, set()
    for _ in range(127):
        orbit.add(x)
        x = multiply(2, x)
    assert x == 1 and len(orbit) == 127
    f = np.array([(-1)**((72 & multiply(x, multiply(x, x))).bit_count())
                  for x in range(64, 128)])
    ranks = []
    for k in range(1, 6):
        a = f.reshape(-1, 1 << k)
        rank = np.linalg.matrix_rank(a)
        assert rank == len(set(map(tuple, (a*a[0, :]).T)))
        ranks.append(int(log2(rank)))
    assert ranks == [0, 1, 2, 1, 0]
    laws, swap, cost = triangle()
    for j in range(1, 6):
        for suffix in range(64 >> j):
            average = np.zeros((9, 9))
            for prefix in range(1 << j):
                sign = f[(suffix << j) | prefix]
                for pad in (1, -1):
                    rho = laws[sign*pad]
                    # Left retains pad. Right tests the swap after delivery.
                    assert pad*np.trace(swap@rho) == 32*sign
                    average += rho / (32*(2 << j))
            assert abs(entropy(average)-2*cost) < 1.e-13
    separate = sum(min(cost, r/2) for r in ranks)
    assert .83 < cost < .84 and separate < 2
    print("mask 72 ranks", ranks)
    print("two free ends", sum(ranks)/2, "payload", f"{cost:.10f}",
          "separate upper", f"{separate:.10f}")


if __name__ == '__main__':
    main()
