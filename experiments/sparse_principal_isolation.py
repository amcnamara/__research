"""Check sharp pinning and hash bounds against actual three-readout principal supports."""

from itertools import combinations, product
from math import comb
from random import Random

from modular_principal_isolation import mask_counts


def cactus(types):
    n = 3 + 2*len(types)
    a = [[0]*n for _ in range(n)]
    def edge(i, j):
        a[i][j] = a[j][i] = 1
    cycle = [0,1,2]
    optional = []
    for index, kind in enumerate(types):
        i = 3+2*index
        if kind == 'in':
            cycle.extend([i,i+1])
        elif kind == 'out':
            edge(0,i)
            edge(0,i+1)
        else:
            edge(0,i)
            edge(i,i+1)
            optional.append((1 << i) | (1 << (i+1)))
    for u,v in zip(cycle,cycle[1:]+cycle[:1]):
        edge(u,v)
    base = sum(1 << i for i in cycle)
    masks = {base}
    for pair in optional:
        masks |= {s | pair for s in masks}
    return a,[7,2,4]+[0]*(n-3),masks


def check_cacti():
    checked = 0
    for m in range(4):
        for types in product(('in','free','out'),repeat=m):
            matrix,labels,words = cactus(types)
            _,exact,_ = mask_counts(matrix,labels)
            # Independently compare the whole zeta transform, including the
            # supports in which a pendant vertex would be matched to the root.
            for retained,count in enumerate(exact):
                assert count == sum((s & ~retained) == 0 for s in words)
                checked += 1
    return checked


def check_coordinate_queries():
    m = 5
    comparisons = 0
    for d in range(1,m+1):
        types = [list(t) for t in product((-1,0,1),repeat=m) if t.count(-1) == d]
        for pins in product((-1,0,1),repeat=m):
            touched = sum(x>=0 for x in pins)
            odd = sum(all((pin >= 0 if forced == -1 else pin in (-1,forced))
                          for pin,forced in zip(pins,pattern)) for pattern in types)
            expected = comb(touched,d)*(2**(m-touched)) if touched >= d else 0
            assert odd == expected
            comparisons += 1
    return comparisons


def check_zeta():
    n = 4
    patterns = 1 << n
    slices = [sum(1 << x for x in range(patterns) if not (x & pins))
              for pins in range(patterns)]
    checked = 0
    for family in range(1,1 << patterns):
        odd = [p for p,slice_mask in enumerate(slices) if (family & slice_mask).bit_count() % 2]
        pin = min(odd,key=int.bit_count)
        assert 1 << pin.bit_count() <= family.bit_count()
        for restriction in range(patterns):
            if restriction & ~pin:
                continue
            count = sum((family >> x) & 1 for x in range(patterns) if x & pin == restriction)
            assert count % 2
        checked += 1
    return checked


def polynomial_remainder(value, divisor):
    while value.bit_length() >= divisor.bit_length():
        value ^= divisor << (value.bit_length()-divisor.bit_length())
    return value


def field_modulus(k):
    for p in range((1 << k)|1, 1 << (k+1),2):
        if all(polynomial_remainder(p,d)
               for deg in range(1,k//2+1) for d in range(1 << deg,1 << (deg+1))):
            return p
    raise AssertionError('irreducible polynomial missing')


def multiply(a,b,p):
    val = 0
    while b:
        if b & 1:
            val ^= a
        a <<= 1
        b >>= 1
    return polynomial_remainder(val,p)


def eval_hash(x,z,p):
    val = 0
    for bit in range(x.bit_length()-1,-1,-1):
        val = multiply(val,z,p) ^ ((x >> bit) & 1)
    return val


def check_hashes():
    rng = Random(345177)
    checked = 0
    for n,t in product((5,9,12),(1,2,3,5,8)):
        k = max(1, ((n-1)*comb(t,2)).bit_length())
        p = field_modulus(k)
        for _ in range(4):
            words = rng.sample(range(1 << n),t)
            for z in range(1 << k):
                image = {eval_hash(x,z,p) for x in words}
                if len(image) == t:
                    break
            else:
                raise AssertionError('no injective hash')
            d = t.bit_length()-1
            coordinate_sets = [mask for mask in range(1 << k) if mask.bit_count() <= d]
            assert any(sum(not (x & mask) for x in image) % 2 for mask in coordinate_sets)
            assert any(any(sum((x & mask) == target for x in image) == 1
                           for target in {x & mask for x in image}) for mask in coordinate_sets)
            checked += 1
    return checked


if __name__ == '__main__':
    print('Cactus restricted discrepancy counts:',check_cacti())
    print('Pair-pin success probabilities:',check_coordinate_queries())
    print('Four-bit family zeta bounds:',check_zeta())
    print('Sparse affine and homogeneous hash families:',check_hashes())
