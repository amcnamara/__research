"""Checks of the joint quartet-kernel sampler and paired quotient identities."""
from collections import Counter
from itertools import product
from random import Random
from first_jet_density import rank
from low_degree_invertible_matrices import add, column_map, invert, mul, unit
from typed_jet_density import reducer


def extended(basis, cols):
    out = list(basis)
    for x in cols:
        if rank(out+[x]) > len(out):
            out.append(x)
    return out


def repair_probabilities():
    count = 0
    n,r = 3,1
    for trial in product(range(1 << n),repeat=n):
        if not trial[0] or rank(trial) != n-1:
            continue
        success = 0
        for u in range(1 << n):
            for v in range(0,1 << n,2):
                corrected = [x ^ (u if (v >> i) & 1 else 0) for i,x in enumerate(trial)]
                assert corrected[0] == trial[0]
                success += invert(corrected) is not None
        assert success == (1 << (2*n-r-2))
        count += 1
    return count


def uniform_kernel():
    freq = Counter()
    for cols in product(range(8),repeat=4):
        _,ker = reducer(cols)
        if len(ker) == 1:
            freq[ker[0]] += 1
    assert freq == {x:168 for x in range(1,16)}
    return sum(freq.values())


def canonical(a,b,c):
    s,n = a+b,a+b+c
    D = 2*s
    u = max(0,D-n)
    pivot_start = 2*a+b
    diagonal = [sum(1 << (off+i) for off in (0,a,2*a,pivot_start)) for i in range(u)]
    pivots = ((1 << u)-1) << pivot_start
    kept = [i for i in range(D) if not (pivots >> i) & 1]
    cols = []
    for i in range(D):
        x = 1 << i
        if (x & pivots):
            x ^= diagonal[i-pivot_start]
        cols.append(sum(((x >> p) & 1) << j for j,p in enumerate(kept)))
    assert not any(column_map(cols,z) for z in diagonal)
    assert rank(cols) == min(D,n)
    return [cols[:a],cols[a:2*a]],[cols[2*a:2*a+b],cols[2*a+b:]]


def quotient_checks():
    rng = Random(8202)
    total = 0
    for a,b,c in product(range(1,5),repeat=3):
        if c < max(a,b):
            continue
        s,n = a+b,a+b+c
        us,vs = canonical(a,b,c)
        for i in range(2):
            first = us[0]+vs[i]
            second = us[1]+vs[1^i]
            ker = reducer(first+second)[1]
            shared = [column_map(first,x & ((1 << s)-1)) for x in ker]
            assert rank(shared) == max(0,s-c)
            u = len(shared)
            b0 = extended(shared,first)[u:]
            b1 = extended(shared,second)[u:]
            basis = extended(shared+b0+b1,unit(n))
            inverse = invert(basis)
            assert inverse is not None
            for _ in range(35):
                ws = [rng.randrange(1 << n) for _ in range(c)]
                w = mul(inverse,ws)
                l = s-u
                rest = [x >> (u+2*l) for x in w]
                other1 = [((x >> (u+l)) & ((1<<l)-1)) | (r << l) for x,r in zip(w,rest)]
                other0 = [((x >> u) & ((1<<l)-1)) | (r << l) for x,r in zip(w,rest)]
                assert (rank(first+ws) == n) == (rank(other1) == c)
                assert (rank(second+ws) == n) == (rank(other0) == c)
                total += 2
    return total


def rectangles():
    rng = Random(586)
    count = 0
    for s in range(1,5):
        for t in range(s,7):
            n = s+t
            eye = unit(n)
            for _ in range(60):
                ws = [rng.randrange(1 << n) for i in range(t)]
                mask = (1<<s)-1
                x,y = [v & mask for v in ws], [(v>>s) & mask for v in ws]
                rest = [v >> (2*s) for v in ws]
                for left, small in ((eye[:s],y),(eye[s:2*s],x),(add(eye[:s],eye[s:2*s]), add(x,y))):
                    quot = [u | (v << s) for u,v in zip(small,rest)]
                    assert (rank(list(left)+ws) == n) == (rank(quot) == t)
                    count += 1
    return count


if __name__ == '__main__':
    print(f'{repair_probabilities()} exact near-injection repair rates, {uniform_kernel()} kernel samples, '
          f'{quotient_checks()} quartet intersections and {rectangles()} three-line rectangle tests passed')
