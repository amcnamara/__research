"""Project binary-chain tests, validate the edges, and emit original address rows."""

from functools import lru_cache
from itertools import product
from random import Random

from check_group_projections_at_the_public_chain import ladder, tetra
from compressed_public_address_on_a_verified_sat_assignment import Selector
from near_uniform_protected_syndromes_by_affine_sampling import Field
from projecting_active_public_chains_before_materializing_the_monomials import (
    Projection, direct_trial, parse, valid,
)


def selector(rows, sign, x):
    if x is None or not valid(rows,x):
        return None
    word = {j: (x >> (j-1)) & 1 for j in range(1,len(parse(rows)[1])+1)}
    return Selector(word,rows,sign)


def reader(rows, sign, randbits):
    return selector(rows, sign, direct_trial(rows,randbits))


def short():
    """Exhaust the four-symbol two-slot law, projecting each edge separately."""
    rows = tetra(1)
    p = Projection(rows, [1,2,3,1,2,3])
    f = Field(4)
    bits = tuple(range(4))

    @lru_cache(maxsize=None)
    def data(z,h,w,t):
        # The padded exponents of (1,edge bit) are 1 and 3.
        cube = f.mul(f.mul(z,z),z)
        c = f.mul(f.mul(w,w),w)
        a = (z & h).bit_count()%2 + 2*((cube & h).bit_count()%2)
        b = (w & t).bit_count()%2 + 2*((c & t).bit_count()%2)
        return a,b

    @lru_cache(maxsize=None)
    def scores(a,b):
        result = []
        for i in range(1,p.m+1):
            tags = tuple((t&1) | ((t>>1) << i) for t in (a,b))
            result.append(p.affine_product(tags))
        for label in (1,3):
            result.append(((label & a).bit_count() % 2) * ((label & b).bit_count() % 2))
        return tuple(result)

    counts = [0]*(p.m+2)
    losses = [[0,0] for _ in range(p.m)]
    addresses = 0
    for x in product(bits,repeat=8):
        z,h,w,u,v,y,xi,t = x
        a,b = data(z,h,w,t)
        # In the second slot xi multiplies the evaluated value, not its argument.
        # Express it on the form by pulling the binary functional back instead.
        mask = sum(((t & f.mul(1 << i,xi)).bit_count()%2) << i for i in range(2))
        c,d = data(z^u,h^v,w^y,mask)
        observed = [j^k for j,k in zip(scores(a,b),scores(c,d),strict=True)]
        for i,xbit in enumerate(observed):
            counts[i] += xbit
            if i < p.m:
                for vbit in (0,1):
                    losses[i][vbit] += xbit ^ observed[p.m+vbit]
        addresses += 1
    assert all(z.count(0) == 1 for z in losses)
    answer = sum(row.index(0) << i for i,row in enumerate(losses))
    assert len(set(counts)) == 2 and answer == p.direct() == 9
    print("short addresses, ones, recovered mask",addresses,counts,answer)
    return rows, answer


def probe(field, s):
    assert (s.d,s.m,s.Q) == (20,649,1<<38)
    # Fix all but the first binary mask, which is nonzero on the even slots.
    start = [0,1]*19+[2]
    direction = [0]*39
    direction[1] = 1
    a = s.evaluate(field,2)
    b = s.dense(field,start,direction,7)
    assert a and b == field.eval([a if not i%2 else 0 for i in range(649)],7)
    assert b
    h = b & -b
    h = min(h,field.rotation(h),field.rotation(field.rotation(h)))
    triple, lead, stitch = s.address_rows(field,start,direction,7,h)
    assert sum(triple) == 2 and any(lead) and lead == stitch
    print("labels, evaluation, dense, triple, lead, stitch",s.labels,a,b,triple,lead,stitch)


if __name__ == "__main__":
    data, answer = short()
    rng = Random(71)
    assert reader(tetra(0),0,rng.getrandbits) is None
    field = Field(1 << 38)
    for sign in range(2):
        probe(field,selector(data,sign,answer))
        probe(field,reader(ladder(6,sign),sign,rng.getrandbits))
