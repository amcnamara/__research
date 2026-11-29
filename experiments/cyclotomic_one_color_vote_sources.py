"""Explicit proper linear vote-pin obstructions and exact cyclic discrepancy certificates."""

from math import isqrt

from signed_literal_votes_on_matching_error_sources import balanced_layer_corner


def slope_classes(prime):
    if prime < 193 or prime % 64 != 1 or any(prime % d == 0 for d in range(2,isqrt(prime)+1)):
        raise ValueError("use a prime congruent to one modulo 64 with at least three slopes per class")
    order = prime-1
    factors = []
    left = order
    for d in range(2,isqrt(order)+1):
        if left%d == 0:
            factors.append(d)
            while left%d == 0:
                left //= d
    if left > 1:
        factors.append(left)
    generator = next(g for g in range(2,prime) if all(pow(g,order//d,prime)!=1 for d in factors))
    result = [-1]*prime
    value = 1
    for exponent in range(order):
        result[value] = exponent%64
        value = value*generator%prime
    return result


def signed_rows(prime, classes, switch=0, mark_matching=True):
    """Binary types and cyclic coordinates are indexed consecutively within each public color."""
    marked = (classes.index(0),classes.index(33))
    for delta in range(1,prime):
        level = classes[delta]
        parity = int(level>=33)
        relative = balanced_layer_corner(parity,level-33*parity)
        for typ in range(8):
            if typ.bit_count()%2 != parity:
                continue
            for u in range(prime):
                corner = typ^relative
                if mark_matching and typ == 7*parity and delta == marked[parity]:
                    corner = (3,5,6)[(typ+u)%3]
                sites = [1+(2*j+((typ>>j)&1))*prime+(u+j*delta)%prime for j in range(3)]
                yield tuple(-site if ((corner>>j)^(switch>>(site-1)))&1 else site
                            for j,site in enumerate(sites))


def kernels(prime, classes):
    for fixed in range(3):
        for complement in (0,1):
            coeff = [0]*prime
            for delta,level in enumerate(classes):
                if level < 0:
                    continue
                parity = int(level>=33)
                mask = balanced_layer_corner(parity,level-33*parity)
                if (mask>>fixed)&1 == complement:
                    coeff[delta] = 1-2*parity
            yield fixed,complement,coeff


def cyclic_convolution(x,y):
    """Exact signed cyclic convolution by carry-free integer multiplication."""
    q = len(x)
    if not q or len(y) != q:
        raise ValueError("both vectors must have the same positive length")
    a = max(0,-min(x))
    b = max(0,-min(y))
    top_x, top_y = max(x)+a, max(y)+b
    width = max(1,(max(top_x,top_y,q*top_x*top_y).bit_length()+7)//8)
    def pack(values, shift):
        return int.from_bytes(b"".join((v+shift).to_bytes(width,"little") for v in values),"little")
    packed = (pack(x,a)*pack(y,b)).to_bytes(2*q*width,"little")
    linear = [int.from_bytes(packed[j:j+width],"little") for j in range(0,len(packed),width)]
    correction = a*sum(y)+b*sum(x)+q*a*b
    return [linear[i]+linear[q+i]-correction for i in range(q)]


def spectral_power_bound(coeff, power):
    """Upper bound for every nontrivial |Fourier coefficient|^(2*power) on the 64 slope classes."""
    if power < 1 or power & (power-1):
        raise ValueError("use a positive power of two")
    q = len(coeff)
    correlations = cyclic_convolution(coeff, [coeff[-i] for i in range(q)])
    step = 1
    while step < power:
        correlations = cyclic_convolution(correlations,correlations)
        step *= 2
    total = q*correlations[0] - sum(coeff)**(2*power)
    bound,rem = divmod(total,(q-1)//64)
    if rem:
        raise ArithmeticError("the trace is incompatible with the multiplicative orbit size")
    return bound


def integral_norm_ceiling(bound, exponent):
    low,high = -1,1
    while high**exponent < bound:
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if mid**exponent >= bound:
            high = mid
        else:
            low = mid
    return high
