"""Invert selected regular triple addresses before testing the pair chart."""
from functools import cache
from itertools import combinations_with_replacement
from random import Random

from read_one_integer_from_numbered_syndrome_rows import indices, moduli, remainder, xor
from reading_fixed_activation_headers_on_numbered_demands import pairs
from regular_three_check_amplification_of_binary_tensor_triples import field_triples


def check(q,n):
    f = next(moduli(q))
    k,start = 3,57
    rng = Random(547+q+n)
    matrix = {}
    for a,b in combinations_with_replacement(range(n),2):
        matrix[a,b] = matrix[b,a] = rng.getrandbits(71)
    def rotate(x):
        lo = (q-1)//3
        return ((x&lo)<<1) ^ (x&~lo) ^ ((x&~lo)>>1)
    orbits = [(u,rotate(u),rotate(rotate(u))) for u in range(1,q)
              if u<min(rotate(u),rotate(rotate(u)))]
    @cache
    def row(v):
        point,mask = divmod(v,q)
        assert mask.bit_count()==1
        p = 1
        out = []
        for j in range(n):
            if (mask&p).bit_count()%2:
                out.append(j)
            p = remainder(xor(point<<i for i in indices(p)),f)
        return out

    actual = list(field_triples(q)) if q==4 else None
    seen = set()
    class Encoded:
        damage = -1

        def __getitem__(self,offset):
            batch,port = divmod(offset-start,3)
            triple,_ = divmod(batch,k)
            rest,z = divmod(triple,q*q)
            rest,y = divmod(rest,q*q)
            orbit,point = divmod(rest,q)
            x = q*point+orbits[orbit][port]
            assert x==y
            if actual is not None:
                assert actual[triple][port]==(x*q*q+y)*q*q+z
            seen.add(offset)
            # T(x,x,z) after cancellation in the two repeated arguments.
            return xor(matrix[i,j] for i in row(x) for j in row(z))^int(offset==self.damage)

    space = Encoded()
    ds,cell = pairs(space,(q,k,start),f,n)
    assert len(seen)==k*n*(n+1)//2
    assert ds==[matrix[i,i] for i in range(n)]
    assert all(cell(i,j)==v for (i,j),v in matrix.items())
    space.damage = min(seen)
    try:
        pairs(space,(q,k,start),f,n)
    except ValueError as e:
        assert str(e)=="inconsistent affine repetition"
    else:
        raise AssertionError("stale copy")
    print("addresses",q,n,len(seen),len(matrix))


if __name__=="__main__":
    for q,n in ((4,4),(16,9),(64,1),(256,4),(1024,16),(4096,64)):
        check(q,n)
