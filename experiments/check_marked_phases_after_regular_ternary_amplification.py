"""Stream every ternary check and verify the lifts and all marked kernel costs."""

from itertools import product
from random import Random

from reading_a_forced_bit_in_the_phase_of_an_affine_sat_file import linear_basis, span
from check_uniform_repetition_and_ternary_prism_offsets import orthogonal
from regular_three_check_amplification_of_binary_tensor_triples import (
    ExactRegular, TernaryLift, field_triples, triple_rows,
)
from tagged_rings_for_exact_affine_prism_switches import parity


def test_local():
    basic = 0
    for k in range(2,9):
        rows = list(triple_rows(0,k))
        assert len(rows) == 3*k-2
        assert len(linear_basis(sum(1<<j for j in row) for row in rows)) == len(rows)
        degrees = [sum(j in row for row in rows) for j in range(3*k)]
        assert [(i,3-d) for i,d in enumerate(degrees) if d!=3] == [
            (0,1),(1,1),(3*k-3,1),(3*k-2,1),(3*k-1,2)]
        if k<=5:
            for x in product(range(2),repeat=3*k):
                ok = all(sum(x[j] for j in row)%2==0 for row in rows)
                assert ok == (x == x[:3]*k and sum(x[:3])%2 == 0)
                basic += 1
    for a,b,c,u,v in product(range(2),repeat=5):
        ok = (a^u^v)==(b^u^v)==(c^u^v)==(a^b^c)==0
        assert ok == (a==b==c==0 and u==v)
    # q = 4 is the smallest complete form grouping. Count every coordinate.
    all_groups = list(field_triples(4))
    flat = [x for g in all_groups for x in g]
    assert sorted(flat)==[i for i in range(4**6) if (i//4**4)%4]
    for g in all_groups:
        assert len({x//4**5 for x in g})==len({x%4**4 for x in g})==1
        assert not (((g[0]^g[1]^g[2])//4**4)%4)
    print("Short chains, assignments, tap rows and ordered form triples",7,basic,32,len(all_groups))


def replay(name, triples, pairs, mark):
    checks = orthogonal(64,pairs)
    required = 1<<(len(checks)-1)
    lift = TernaryLift(64,checks,mark,required)
    mat = ExactRegular(lift,triples)
    assert mat.size == 8*mat.t and mat.k*64>=128*mat.fixed
    words = span([v for _,v in pairs])
    tags = [parity(x&checks[-1]) for x in words]
    ys = [parity(mark & x) for x in words]
    costs = []
    # Pack a separate bit for each source word. There are at most eight.
    packed = bytearray(mat.size)
    for i,x in enumerate(words):
        z = mat.lift(x)
        assert z[mat.marker] == ys[i] and len(z)==mat.size
        for k,bit in enumerate(z):
            if bit:
                packed[k] |= 1<<i
        costs.append(sum(z))
        low = mat.k*x.bit_count()
        assert low <= costs[i] <= low+mat.fixed
        if x.bit_count() <= 8:
            assert costs[i] <= mat.t
    odd = [p for p,h,y in zip(costs,tags,ys) if y and not h]
    answers = {y for p,h,y in zip(costs,tags,ys) if h and p<=mat.t}
    if len(answers)>1:
        assert odd and min(odd) <= 2*mat.t
    else:
        assert answers and all(w>2*mat.t for w in odd)
    # Stream a random seed and the entire pair of affine files while checking
    # all lifted syndromes. The same seed gives exactly one sign difference.
    want = sum(h<<i for i,h in enumerate(tags))
    got = []
    rng = Random(1281)
    tally = rowcount = 0
    degrees = bytearray(mat.size)
    file0 = bytearray(mat.size)
    for i,(a,b,c) in enumerate(mat.rows()):
        assert a!=b and b!=c and c!=a
        rowcount += 1
        degrees[a] += 1
        degrees[b] += 1
        degrees[c] += 1
        value = packed[a]^packed[b]^packed[c]
        if value:
            assert value == want
            got.append(i)
        if rng.getrandbits(1):
            file0[a] ^= 1
            file0[b] ^= 1
            file0[c] ^= 1
            tally ^= value
    assert rowcount == mat.size and set(degrees)=={3}
    assert tuple(got) == mat.ones
    checked = [0,0]
    for j,s in enumerate(file0):
        if s:
            checked[0] ^= packed[j]
        if s ^ (j == mat.marker):
            checked[1] ^= packed[j]
    assert checked[0] == tally
    assert checked[1]^checked[0] == sum(y<<i for i,y in enumerate(ys))
    print(name, "core, repeat, final rows, t, answers, odd minimum, all origin costs",
          mat.fixed,mat.k,mat.size,mat.t,sorted(answers),min(odd,default=None),costs,flush=True)


if __name__ == "__main__":
    test_local()
    # One block, two labels, all four binary forms in each tensor mode.
    groups = [(16+j,32+j,48+j) for j in range(16)]
    a = sum(1<<(16*i+4*j+k) for i,j,k in product((1,3),repeat=3))
    b = sum(1<<(16*i+4*j+k) for i,j,k in product((2,3),repeat=3))
    for i,pairs in enumerate(([(21,a)],[(42,b)],[(21,a),(42,b)])):
        replay("cubic"+str(i),groups,pairs,1<<42)
    # An offset protected only locally, with no elimination shortcut.
    decoy = [(3*i,3*i+1,3*i+2) for i in range(16)]
    def word(start,n):
        return sum(3<<(3*i) for i in range(start,start+n))
    values = [(0,word(0,4)),(12,word(4,4)),(24,word(8,5))]
    replay("decoy0",decoy,values,1<<24)
    replay("decoy1",decoy,values,1|(1<<12))
