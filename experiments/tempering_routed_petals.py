"""Exact conditional moments, matched petal factors and finite tempering-flow controls."""

from fractions import Fraction as F
from itertools import product
from math import comb


def weights(Q, s):
    B = (Q + 1/Q)/2
    return tuple((Q**(j*(3-j))*B**(3-j))**s for j in range(4))


def petal_table(w, g):
    return {(a, b): w[g+a+b] for a, b in product(range(2), repeat=2)}


def old_weights(w):
    """One positive proper complement row and the planar three-row zero pin."""
    out = {}
    for g, c, x, y, z, t in product(range(2), repeat=6):
        occupancies = [g+c+y, x+y+z, x+y+t, x+z+t]
        value = 1
        for j in occupancies:
            value *= w[j]
        out[g, c, x, y, z, t] = value
    return out


def macro(w, n):
    Z, success = [], []
    for g in (0, 1):
        table = petal_table(w, g)
        Z.append(sum(table.values()))
        success.append(table[0, 0]+table[0, 1])
    result = {}
    olds = old_weights(w)
    for g, c in product(range(2), repeat=2):
        outer = sum(v for key, v in olds.items() if key[:2] == (g, c))
        for zeros in range(n+1):
            result[g,c,zeros] = (outer * Z[c]**n * comb(n, zeros)
                                 * success[g]**zeros * (Z[g]-success[g])**(n-zeros))
    return Z, success, result


def local_controls():
    tests = 0
    for q in [F(1), F(17,16), F(5,4), F(3,2), F(578,353), F(2)]:
        for s in [0, 1, 2, 3, 4, 8, 16, 32]:
            w = weights(q, s)
            Z, a, table = macro(w, 2)
            assert F(1,3) <= a[0]/Z[0] <= F(1,2) and a[1]/Z[1] >= F(1,2) and Z[1] <= Z[0]
            ratio = w[1]/w[2]
            if ratio <= F(4,3):
                assert a[1]/Z[1] <= F(7,10)
            elif ratio >= 16:
                assert a[1]/Z[1] >= F(17,19)
            else:
                assert Z[1]/Z[0] <= F(13,14)
            assert sum(v for (g,c,k),v in table.items() if not g)*65 >= sum(table.values())
            # Independent enumeration on both sides of two physical clause copies per switch.
            for g, c in product(range(2), repeat=2):
                direct = [0]*3
                left, right = petal_table(w, g), petal_table(w, c)
                for first, second in product(left, repeat=2):
                    for third, fourth in product(right, repeat=2):
                        k = int(not first[0])+int(not second[0])
                        direct[k] += left[first]*left[second]*right[third]*right[fourth]
                outer = sum(v for key,v in old_weights(w).items() if key[:2] == (g,c))
                assert [v*outer for v in direct] == [table[g,c,k] for k in range(3)]
                if c == 1-g:
                    assert sum(direct) == (Z[0]*Z[1])**2
            tests += 1
    return tests


def tempering_flow():
    """Metropolis data steps plus all neighboring temperature edges on a small exact state space."""
    n = 8
    temps = [(F(1), 0), (F(2), 1), (F(3,2), 4), (F(2), 16)]
    law = {}
    for j,(q,s) in enumerate(temps):
        _, _, raw = macro(weights(q,s), n)
        norm = sum(raw.values())*len(temps)
        law.update({(j, g, c, k): v/norm for (g,c,k),v in raw.items()})
    def phase(state):
        _, g, _, k = state
        return g == 1 and 4*k >= 3*n
    def boundary(state):
        _, g, _, k = state
        return k >= 3*n/4-1 if not g else abs(k-3*n/4) <= 1
    def complement(state):
        j, g, c, k = state
        return j, 1-g, 1-c, n-k
    symmetric = lambda state: phase(state) or phase(complement(state))
    band = lambda state: boundary(state) or boundary(complement(state))
    for a in law:
        for b in law:
            if min(abs(a[3]-b[3]), abs(n-a[3]-b[3])) <= 1 and symmetric(a) != symmetric(b):
                assert band(a) or band(b)
    flow = F(0)
    pairs = 0
    for a, v in law.items():
        j,g,c,k = a
        # Symmetric proposal of size at most 1/8 per neighbor; unused probability stays.
        steps = [(j+1,g,c,k), (j-1,g,c,k), (j,1-g,c,k), (j,g,1-c,k),
                 (j,g,c,k+1), (j,g,c,k-1)]
        for b in steps:
            if b not in law or phase(a) or not phase(b):
                continue
            assert boundary(a) or boundary(b)
            assert j == b[0]  # common fugacity updates leave the phase unchanged
            flow += min(v, law[b])/8
            pairs += 1
    bound = sum(v for state, v in law.items() if boundary(state))
    assert 0 < flow <= 2*bound
    return len(law), pairs, float(flow), float(bound)


if __name__ == "__main__":
    print("rational temperature/fugacity parameter pairs", local_controls())
    print("tempering states, entry adjacencies, exact-flow decimal, boundary decimal", *tempering_flow())
