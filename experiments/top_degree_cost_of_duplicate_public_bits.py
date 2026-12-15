"""Two independent checks on the pair construction. The challenge bit is public.

The first checks the seven-term formula in an actual public layout.
The second computes the missing top component at the cap of an input.
No arbitrary-input timer or uniform observer is supplied.
"""
from collections import Counter
from itertools import product

from check_a_signed_answer_without_the_selecting_polynomial import words
from check_rank_timing_on_two_signed_products import formula, setup
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, parity
from reading_a_surviving_bit_by_splitting_public_multiplication_maps import Closure
from recovering_a_witness_from_an_unsigned_public_duration import pair_chart, walsh
from testing_the_rank_profile_of_a_signed_power_mask import cell_layout, top_table


def density():
    c = pair_chart(3,formula([5]))
    p, clock = setup(c)
    y, w = words(c.length,c.rows)
    x0, x1 = 2*y+1, 2*w+1
    diff = p.field.tag(y,p.t) ^ p.field.tag(w,p.t)
    # A full affine row and a three-bit mask subspace, the latter
    # including the polarity. The other mask positions are fixed.
    i = (diff & -diff).bit_length()-1
    tagbit = 1 << (8+1)
    assert i>0
    co = [x0,x1,x0^x1,tagbit,x0^tagbit,x1^tagbit,x0^x1^tagbit]
    weights = [1,1,2,1,1,1,1]
    den, trace = [], []
    census = Counter()
    for code in range(2048):
        row, a = code & 255, code >> 8
        h = (a & 1) + (((a >> 1) & 1) << i)
        z = a >> 2
        hist = p.history(1,4,[row]+[0]*(p.q-2),h,z)
        hit = [v for v in (y,w) if not parity((2*v+1)&row)]
        b = {z ^ parity(p.field.tag(v,p.t)&h) for v in hit}
        s = int(len(hit)==1)
        d = int(len(hit)==2 and len(b)==1)
        den.append(2*s-8*d)
        census[len(hit),len(b)] += 1
        rank = clock.pulse(hist)
        assert rank == 1-2*s
        # Alter the clock even on dead and flexible settings.
        trace.append(17*rank + (a+row)%11 + (3+z if len(b)!=1 else 0))
        assert den[-1] == -sum(t*(-1)**parity(code & mode)
                               for t, mode in zip(weights, co, strict=True))
    all_co = walsh(den)
    assert {i:x for i,x in enumerate(all_co) if x} == {
        u:-2048*t for u,t in zip(co,weights,strict=True)}
    actual = sum(a*b for a,b in zip(den,trace,strict=True))
    W = walsh(trace)
    assert actual == -sum(t*W[u] for t,u in zip(weights,co,strict=True))
    assert abs(actual) <= 8*max(abs(W[u]) for u in co)
    for u in co:
        if u & 255:
            assert c.decode(u & 255)==[5]
        else:
            assert c.decode(diff,mask=True)==[5]
    print("seven modes",co,actual,census)


def draw(n, cs, d, row, terms=(), b=0):
    c = Closure(n,d)
    for clause in cs:
        c.add(c.failure(clause))
    if row is not None:
        c.add(row)
    if terms:
        c.add(b ^ sum(1 << c.location[m] for m in terms))
    return c.dims()


def arm_rows(n,row):
    return (row & ((1 << (n+1))-1),
            (row & ((1 << (n+1))-1)) ^ (row >> (n+1)))


def compare(blocks, cap, row, tag=None, b=0):
    n = 6*blocks
    src = cell_layout(blocks,0)
    c = pair_chart(n,src)
    polys = tag or [(),(),()]
    actual = draw(c.length,c.rows,cap,row,polys[0],b)
    arms = [draw(n,src,cap,u,poly,b)
            for u,poly in zip(arm_rows(n,row),polys[1:],strict=True)]
    sums = tuple(a+b for a,b in zip(*arms,strict=True))
    assert actual[0] == int(sums[0]>0) or cap == 3
    return actual,sums


def top():
    # Outside exactness: at cap three the two individual restrictions
    # fully decide this particular cell, and the combined closure cannot.
    # Leave the final product coefficient fixed while changing the free bit.
    for c in range(2):
        a,s = compare(1,3,10584^c)
        print("one outside",c,a,s)
        assert a == (1,12,32,41) and s == ((2,)*4 if not c else (0,)*4)
        a,s = compare(1,4,10584^c)
        assert a[1:] == s[1:]
        print("one lifted",c,a,s)

    n, top = 12, 22
    # One legal mask on the 25-name source, using the seventh power.
    f = Alphabet(2*n+1)
    h = 18401 << (1+3*f.degree)
    table = top_table(2*n+1,2*n+1,4,3)
    full = {v for v,t in table.items() if parity(h&t)}
    assert max(m.bit_count() for m in full)==3
    polys = [full]
    for bit in (0,1):
        terms = set()
        for m in full:
            if not bit and m >> n:
                continue
            name = (m & ((1 << n)-1)) | (m >> (n+1))
            terms.symmetric_difference_update([name])
        polys.append(terms)
    for c,e in product(range(2),repeat=2):
        row = 50466000 ^ c ^ (e << (n+1))
        a,s = compare(2,3,row)
        assert a == (1,24,134,442) and s == (2,24,134,420)
        assert a[-1]-s[-1] == top
        for b in (0,1):
            a,s = compare(2,3,row,polys,b)
            assert a == (1,24,134,441) and s == (2,24,134,418)
            assert a[-1]-s[-1] == top+1
    print("two cells, all signs",a,s,"lost lifts",top,"plus mask")


if __name__ == "__main__":
    density()
    top()
