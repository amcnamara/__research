"""Integer precomputation for the same ideal Schur rotations at the maximum symmetric delay."""

from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod

from delayed_choice_on_symmetric_prism_signs import Chain, compile_change


def full_laws(signs):
    """Multiply the alternating binomial by one linear factor at every non-change."""
    n = len(signs)-1
    if set(signs) != {0, 1}:
        raise ValueError("two nonempty answer classes required")
    flats = tuple(2*k+1 for k in range(n) if signs[k] == signs[k+1])
    def weight(k):
        return prod(mid-2*k for mid in flats)
    w = [weight(k) for k in range(n+1)]
    coeff = [comb(n, k)*abs(x) for k, x in enumerate(w)]
    z = sum(coeff)//2
    laws = tuple({(k,): Q(v, z) for k, v in enumerate(coeff) if signs[k] == h} for h in (0, 1))
    assert sum(laws[0].values()) == sum(laws[1].values()) == 1
    return n-len(flats), laws, w


def columns(weights, max_degree):
    """Orthogonalize using the two preceding integer columns and the combined measure."""
    current = [1]*len(weights)
    previous = [0]*len(weights)
    last = 1
    for d in range(max_degree+1):
        squares = [x*x*w for x, w in zip(current, weights, strict=True)]
        norm = sum(squares)
        yield current, norm
        if d < max_degree:
            a = sum(i*y for i, y in enumerate(squares))
            b = sum(i*x*y*w for i, (x, y, w) in enumerate(zip(current, previous, weights, strict=True)))
            raw = [(i*norm-a)*x*last-b*y*norm
                   for i, (x, y) in enumerate(zip(current, previous, strict=True))]
            adjust = gcd(*raw)
            assert adjust > 0
            previous, current, last = current, [x//adjust for x in raw], norm


def fast_change(signs):
    n = len(signs)-1
    d, laws, w = full_laws(signs)
    t = (d-1)//2
    blocks = []
    for j in range(t+1):
        weights = [comb(n-2*j, i)*abs(w[i+j]) for i in range(n-2*j+1)]
        normals = []
        for values, norm in columns(weights, t-j):
            v = tuple(Q((-1)**signs[i+j]*x*abs(x)*weights[i], norm)
                      for i, x in enumerate(values))
            normals.append(v)
        layers = tuple((i,) for i in range(j, n-j+1))
        multiplicity = comb(n, j)-(comb(n, j-1) if j else 0)
        blocks.append(Chain((j,), layers, multiplicity, tuple(normals)))
    return t, laws, tuple(blocks)


def check():
    count = 0
    for n in range(1, 9):
        for signs in product((0, 1), repeat=n+1):
            if len(set(signs)) == 1:
                continue
            t, laws, blocks = fast_change(signs)
            assert blocks == compile_change((n,), laws, t)
            count += 1
    print("Nonconstant symmetric functions matching all original rotation normals", count, flush=True)
    for n in (36, 81, 120):
        t, laws, blocks = fast_change([int(i % 3 != 0) for i in range(n+1)])
        rank = sum(len(x.reflections)*x.multiplicity for x in blocks)
        assert rank == sum(comb(n, i) for i in range(t+1))
        prebits = max(p.denominator.bit_length() for h in laws for p in h.values())
        bits = max(y.denominator.bit_length() for b in blocks for v in b.reflections for y in v)
        print("Width, delay, retained dimension, blocks, reflections, law and normal denominator bits",
              n, t, rank, len(blocks), sum(len(b.reflections) for b in blocks), prebits, bits, flush=True)


if __name__ == "__main__":
    check()
