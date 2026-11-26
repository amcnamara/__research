"""Check field-coordinate slice and multiplicative coset parity against explicit slopes."""

from functools import lru_cache
from random import Random
from math import comb

from artin_schreier_interfaces import Field, add
from singer_sat_interfaces import bits, field_det, xor


def check_field(s, rng):
    field = Field(s)
    q = field.order
    generator = next(g for g in range(1,q) if len({field.power(g,j) for j in range(q-1)}) == q-1)
    slices = fibers = 0
    for _ in range(9):
        coeff = [rng.randrange(q) for _ in range(s)]
        def image(u):
            return xor(field.mul(c,field.power(u,1 << i)) for i,c in enumerate(coeff))
        holes = set(range(q)) - {field.mul(image(x),field.power(x,q-2)) for x in range(1,q)}
        @lru_cache(None)
        def moment(e):
            ids = list(bits(e))
            return field_det(field,[[field.power(coeff[(j-i) % s],1 << i) for j in ids] for i in ids])
        assert len(holes) % 2
        poly = {0:1}
        points = list(range(q))
        for k in range(1, s//2+1):
            a = 1 << (k-1)
            trace_terms = [(1 << j,field.power(a,1 << j)) for j in range(s)]
            times_trace = {}
            for e,c in poly.items():
                for power,w in trace_terms:
                    exp = (e+power-1) % (q-1)+1
                    times_trace[exp] = times_trace.get(exp,0) ^ field.mul(c,w)
            zero_side = add(poly,times_trace)
            count = xor(field.mul(c,moment(e)) for e,c in zero_side.items() if c)
            assert count == sum(x in holes and field.trace(field.mul(a,x)) == 0 for x in points) % 2
            required = 0 if count else 1
            poly = zero_side if count else {e:c for e,c in times_trace.items() if c}
            assert all(e.bit_count() <= k for e in poly)
            assert len(poly) <= sum(comb(s,i) for i in range(k+1))
            points = [x for x in points if field.trace(field.mul(a,x)) == required]
            assert len(points) == q >> k and len(holes.intersection(points)) % 2
            slices += 1
        for d in range(1,q):
            if (q-1) % d: continue
            step = (q-1)//d
            h = field.power(generator,step)
            for i in range(d):
                # For all d bins only the nonzero points enter the Fourier test.
                freq = [moment(j*step) ^ int(j==0 and 0 in holes) for j in range(d)]
                actual = xor(field.mul(x,field.power(h,(-i*j) % d)) for j,x in enumerate(freq))
                coset = [field.power(generator,i+d*t) for t in range(step)]
                assert actual == len(holes.intersection(coset)) % 2
                fibers += 1
    return slices,fibers


if __name__ == '__main__':
    rng = Random(252519)
    results = [check_field(s,rng) for s in (3,4,5,6,7)]
    print('Adaptive affine-slice counts and multiplicative fiber parities:',
          tuple(map(sum,zip(*results))))
