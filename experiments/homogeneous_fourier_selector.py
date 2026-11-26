"""Fourier verification for connected and independently switched homogeneous layers."""

from collections import Counter
from fractions import Fraction
from random import Random

from cubic_fourier_accuracy import phase_fourth, walsh


def gadget(z):
    a,b,c,d = [(z >> i) & 1 for i in range(4)]
    return b*c*d ^ a*c*d ^ a*b*c, b*c


def phase_of(mask,terms):
    return sum((mask & term) == term for term in terms) % 2


def selector_test(n, cubics, quadratic_groups, g):
    m = len(quadratic_groups)
    base = list(range(1 << n))
    normal = []
    for s in range(1 << m):
        terms = cubics + [term for i,group in enumerate(quadratic_groups)
                          if s >> i & 1 for term in group]
        normal.append(phase_fourth([phase_of(x,terms) for x in base]))
    a,b = Fraction(5,32),Fraction(11,32)
    target = normal[-1]*b**(g*m)
    layers = []
    for s in range(1 << m):
        sign_bits = []
        local_terms = [term for i,group in enumerate(quadratic_groups)
                       if s >> i & 1 for term in group]
        base_bits = [phase_of(x,cubics+local_terms) for x in base]
        for extra in range(1 << (4*g*m)):
            bit = 0
            for j in range(g*m):
                h,q = gadget((extra >> (4*j)) & 15)
                bit ^= h ^ (((s >> (j//g)) & 1)*q)
            sign_bits.extend(v ^ bit for v in base_bits)
        layers.append(sign_bits)
        j = m-s.bit_count()
        assert phase_fourth(sign_bits) == normal[s]*(a**j*b**(m-j))**g
        if all(len(group) == 1 for group in quadratic_groups):
            assert normal[s] <= 4**j*normal[-1]
    combined = phase_fourth([v for layer in layers for v in layer])
    assert combined >= target/(1 << (3*m))
    if all(len(group) == 1 for group in quadratic_groups):
        upper = (1+(4*float(a/b)**g)**0.25)**(4*m)
        assert float(combined*(1 << (3*m))/target) <= upper + 1e-10
    if m==1:
        trans = [walsh([1-2*x for x in layer]) for layer in layers]
        coexist = Fraction(sum(x*x*y*y for x,y in zip(*trans)),len(layers[0])**4)
        assert 8*combined == normal[0]*a**g + target + 6*coexist
    return len(layers)


if __name__=='__main__':
    h = [gadget(z)[0] for z in range(16)]
    hq = [v ^ gadget(z)[1] for z,v in enumerate(h)]
    assert Counter(map(abs,walsh([1-2*b for b in h]))) == {0:6,4:8,8:2}
    assert Counter(map(abs,walsh([1-2*b for b in hq]))) == {0:8,4:7,12:1}
    rng = Random(8007)
    layers = 0
    for _ in range(5):
        cubics = rng.sample([7,11,13,14],rng.randrange(1,5))
        groups = [[x] for x in rng.sample([3,5,6,9,10,12],2)]
        layers += selector_test(4,cubics,groups,1)
        layers += selector_test(4,cubics,[[group[0] for group in groups]],2)
    print("verified gadget moments",phase_fourth(h),phase_fourth(hq))
    print("conditional layers in literal homogeneous phase transforms",layers)
