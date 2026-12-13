"""The occupied hyperplane trick, and constants for the one-call comparison."""
from fractions import Fraction as F
from itertools import product

from check_high_order_marker_marginals_on_linear_prism_colors import (
    enumerate_piece, piece, connect,
)
from check_hidden_walsh_queries_at_prism_colors import all_masks, walsh
from check_quadratic_counts_on_hidden_prism_incidence_bits import coherent_pair
from hidden_walsh_query_on_the_colored_matched_prism import hidden_piece, parity
from translated_quadratic_counts_on_hidden_prism_incidence_bits import (
    Address, CandidateSpace, synthetic_count,
)


def probe(m, x):
    if m%2 == 0 or not x:
        raise ValueError("expected nonzero word on odd number of bits")
    s = CandidateSpace(m, [x])
    z = s.name(0)
    u = [s.name(1<<i) ^ z for i in range(m-1)]
    return Address(z, tuple(zip(u[::2], u[1::2], strict=True)))


def coherent(m, count):
    # Simulate the address superposition leg by leg. At zero use the
    # uniform answer state, invariant under every answer XOR.
    r = (m-1)//2
    amp = 1 << (m-1-r)
    vector = [1]
    for x in range(1,1<<m):
        y = count(probe(m,x))
        assert y in (-amp, 0, amp)
        vector.append(-1 if y & amp else 1)
    final = walsh(vector)
    assert final.count(0) == (1<<m)-1
    a = final.index(1<<m)
    sign = count(Address(a, ()))
    assert abs(sign) == 1 << (m-1)
    return a, int(sign<0)


def odd(m):
    trials = 0
    for a,d in product(all_masks(m), range(2)):
        def count(query):
            ans = synthetic_count(m,a,d,query)
            if m<=5:
                assert ans==sum(query.spin(y) for y in range(1<<m) if parity(y,a)==d)
            return ans
        assert coherent(m,count)==(a,d)
        trials += 1
    print("Two coherent calls on odd width, oracle cases",m,trials,flush=True)


def actual(m, a):
    left, holes = piece(m, None)
    tests = 0
    for d in (0,1):
        right, chosen = hidden_piece(m, a, d)
        assert chosen == holes
        indices = [right.parts()[2][h][0] for h in holes]
        samples = []
        terms = enumerate_piece(right, holes)
        for _,word in terms:
            v = sum((word >> (k-1) & 1)<<j for j,k in enumerate(indices))
            if v & 1:
                samples.append(v >> 1)
        assert len(samples) == 1 << (m-1)
        def count(query):
            return sum(query.spin(y) for y in samples)
        got = coherent(m,count)
        assert got==(a,d)
        data, split = connect(left,right,holes)
        totals = [0,0]
        for (u,x), (v,y) in product(enumerate_piece(left,holes),terms):
            z = x | (y << (9*left.m))
            if all(sum(z >> (j-1) & 1 for j in row)==1 for row in split.rows):
                assert u==v and split.decode(split.lift(z))==z
                totals[u]+=1
            tests += 1
        assert totals==[1,2-2*got[1]]
        print("Original odd width, hidden, two reads, labels, joins",
              m,(a,d),got,len(data),totals,flush=True)
    return tests


def separating_constants():
    # An elementary Chernoff witness. For X~Bin(n,11/20),
    # E[(9/11)^(X-n/2)] = (sqrt(99/100))^n.
    tail = F(99,100)**512
    assert tail < F(1,145)
    beta = (F(1,10)+tail)/(1-tail)
    assert beta < F(1,9)
    assert (1+3*beta)/4 < F(1,3)
    high = 2*F(4,5)**1024
    assert (high+tail)/(1-tail) < F(1,100)
    assert F(1,9)-F(1,16)>0
    assert F(1,16)-F(1,100)**2>0
    assert F(1,16)*F(1,6)-F(1,100)**2>0
    assert F(1,6)**2-F(1,100)**2-F(1,16)*F(1,9)>0
    print("One-call lower, finite width, bad mass bound, linear bias",
          1024,float(tail),float(beta))


if __name__ == "__main__":
    separating_constants()
    for width in (3,5,7,9):
        odd(width)
    for width in (4,6,8):
        coherent_pair(width)
    print("Labelled odd pairs tested",actual(3,5)+actual(5,22))
