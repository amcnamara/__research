"""Recover all signed evaluation bits from the actual right matchings."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_high_order_marker_marginals_on_linear_prism_colors import (
    connect, enumerate_piece, piece,
)
from check_hidden_walsh_queries_at_prism_colors import all_masks, connected, walsh
from hidden_walsh_query_on_the_colored_matched_prism import hidden_piece, parity
from translated_quadratic_counts_on_hidden_prism_incidence_bits import (
    decide, duals, signal, synthetic_count, triple,
)


class Reader:
    def __init__(self, m, law, cap):
        self.m, self.law, self.cap = m, law, cap
        self.trace = []

    def __call__(self, address):
        assert len(address.products) <= self.cap
        count = self.law(address)
        self.trace.append((address, count))
        return count


def actual(m, a):
    left, holes = piece(m, None)
    choices = enumerate_piece(left, holes)
    for d in (0, 1):
        right, other = hidden_piece(m, a, d)
        assert holes == other
        records = enumerate_piece(right, holes)
        labels = [right.parts()[2][h][0] for h in holes]
        live, off = [], []
        for port, word in records:
            value = sum(((word >> (j-1)) & 1) << i for i, j in enumerate(labels))
            assert port == value
            (live if value & 1 else off).append(value >> 1)
        assert off == [0] and len(live) == 1 << (m-1)
        def count(query):
            return sum(query.spin(x) for x in live)
        read = Reader(m, count, m//2)
        assert decide(m, [], m//2, read) == d and len(read.trace) == 3
        for address, response in read.trace:
            assert response == synthetic_count(m, a, d, address)
        replies = tuple(y for _,y in read.trace)
        tests = 0
        for shift in range(1 << m):
            for address in triple(shift, tuple(1 << i for i in range(4))):
                response = read(address)
                assert response == synthetic_count(m, a, d, address)
                assert address.spin(off[0]) == 1
                assert 1 + response == sum(address.spin(p >> 1) for p, _ in records)
                tests += 1
        # A live sample reduces the question to a single occupied half on
        # odd width. At six bits every nonzero sample uses at most two probes.
        depth = Counter()
        for x in live:
            got = Reader(m, count, m//2)
            assert decide(m, [x], m//2, got) == d
            depth[len(got.trace)] += 1
        data, split = connect(left, right, holes)
        assert connected(data)
        totals = [0,0]
        for (p,x), (u,y) in product(choices, records):
            z = x | (y << (9*left.m))
            valid = all(sum(z >> (j-1) & 1 for j in row)==1 for row in split.rows)
            assert valid == (p==u)
            if valid:
                full = split.lift(z)
                assert (full >> 3) & 1 == p and split.decode(full) == z
                totals[p] += 1
        assert totals == [1, 2-2*d]
        print('Actual m, a, d, live, three responses, translations, one-sample calls, joins',
              m, a, d, len(live), replies, tests, dict(depth), totals, flush=True)

def hunt(m):
    """A transcript splits hidden signs iff no opposite-sign pair agrees."""

    masks=[i for i in range(1<<m) if 2*i.bit_count()>=m]
    branches={}
    pairs=list(combinations(range(m),2))
    for q in range(1<<len(pairs)):
        w=walsh((-1)**sum((q>>k & x>>i & x>>j & 1) for k,(i,j) in enumerate(pairs)) for x in range(1<<m))
        for l in range(1<<m):
            chi=tuple((w[a^l]>0)-(w[a^l]<0) for a in masks)
            key=tuple(tuple(i for i,c in enumerate(chi) if c==e) for e in (-1,0,1))
            if key[::-1] not in branches: branches[key]=(q,l)
    pats=list(branches);n=len(pats)
    candidates=(1<<n)-1
    distinguishers={}
    for i in range(len(masks)):
        for j in range(i,len(masks)):
            bad=0
            for k,(minus,zero,plus) in enumerate(pats):
                if i in zero and j in zero or i in minus and j in plus or j in minus and i in plus:
                    bad|=1<<k
            distinguishers[i,j]=distinguishers[j,i]=candidates^bad
    def good(a,b):
        live=candidates
        for i in a:
            for j in b:
                live &= distinguishers[i,j]
                if not live: return 0
        return live
    assert not good(range(len(masks)),range(len(masks)))
    won=[]
    for key in branches:
        neg,zero,pos=key
        order=[good(neg,pos),good(zero,zero)]
        if all(order):
            won.append([branches[key]]+[branches[pats[(a & -a).bit_length()-1]] for a in order])
    assert (len(branches),len(won)) == {3:(33,32),4:(900,317),5:(11061,4256)}[m]
    print('m',m,'patterns',len(branches),'winning',len(won),won[:1])


def translated(m):
    count = Counter()
    r = 2
    for a in all_masks(m):
        for d, shift in product(range(2), range(1 << m)):
            result = 1
            for A, address in zip(duals(r), triple(shift, (1,2,4,8)), strict=True):
                delta = shift ^ a
                bit = sum(parity(delta & 3, row)*((delta >> (r+i)) & 1)
                          for i, row in enumerate(A)) & 1
                expectation = (-1)**(d ^ bit) if not delta >> (2*r) else 0
                value = sum(address.spin(x) for x in range(1 << m) if parity(a,x)==d)
                base = sum(address.spin(x) for x in range(1 << m))
                assert 2*value-base == expectation << (m-r)
                result *= signal(m, address, value)
            assert result == ((1-2*d) if (shift >> 4)==(a >> 4) else 0)
            count[d,result] += 1
    print("Translated product tests at width",m,dict(count), flush=True)


def coherent_pair(m):
    # Inputs with a full-rank response always give the two known outputs
    # base +/- unit. One query on a pair of addresses is phase kickback
    # against an individually chosen response bit.
    r = m//2
    count = 0
    for a, d in product(all_masks(m), range(2)):
        for shift in (0, 1, a, a^3):
            queries = list(triple(shift, tuple(1 << i for i in range(m))))
            signs = []
            for address in queries[:2]:
                base = address.coefficient(m,0)//2
                unit = 1 << (m-1-r)
                bit = ((base-unit) ^ (base+unit))
                bit &= -bit
                plus = (base+unit) & bit
                ans = synthetic_count(m, a, d, address)
                signs.append(1 if (ans & bit) == plus else -1)
            zero, one = signs[0]+signs[1], signs[0]-signs[1]
            assert (zero*zero, one*one) in ((4,0),(0,4))
            last = queries[-1]
            lastbit = signal(m, last, synthetic_count(m, a, d, last)) < 0
            assert int(bool(one) ^ lastbit) == d
            count += 1
    print("Two coherent calls at width",m,count, flush=True)


def hostile():
    rng = Random(314123458)
    trials = tested = 0
    for m, s, t in ((10,0,3), (17,2,4), (29,11,7), (50,11,18), (124,98,10)):
        for i in range(18):
            a = rng.getrandbits(m)
            if a.bit_count()*2 < m:
                a ^= (1<<m)-1
            d = i%2
            X = []
            # Generate linearly independent live draws for this control.
            pivots = {}
            while len(X)<s:
                x=rng.getrandbits(m)
                if parity(a,x)!=d:
                    continue
                y=x
                while y:
                    j=y.bit_length()-1
                    if j in pivots:
                        y^=pivots[j]
                    else:
                        pivots[j]=y
                        X.append(x)
                        break
            def err(q):
                correct = synthetic_count(m,a,d,q)
                dyadic = 1 << (m-2-t)
                signed = correct - q.coefficient(m,0)//2
                return correct + (1 if signed <= 0 else -1)*(dyadic-1)
            read = Reader(m,err,t)
            assert decide(m,X,t,read) == d
            assert len(read.trace) <= (1 << (m-s-2*t))+(0 if s else 2)
            trials += 1
            tested += len(read.trace)
    print("Strictly inside half the visible amplitude: rows, calls",trials,tested)


def midpoint():
    # One and the same 1/2-accurate file answers both sign classes.
    m = 4
    signs = {x:j%2 for j,x in enumerate(all_masks(m))}
    pairs = list(combinations(range(m), 2))
    cases = 0
    for q in range(1 << len(pairs)):
        truth = [(-1)**sum(q >> k & x >> i & x >> j & 1 for k,(i,j) in enumerate(pairs))
                 for x in range(1 << m)]
        w = walsh(truth)
        for t in range(1 << m):
            common = w[t]
            if q == 0 and t in signs:
                common += (1-2*signs[t]) << (m-1)
            for a,d in signs.items():
                obs = w[t]+(-1)**d*w[t^a]
                assert abs(obs-common) <= 1 << (m-1)
                cases += 1
    print("Same midpoint at tolerance 1/2, signed cells",cases)


if __name__ == '__main__':
    for width in (3,4,5):
        hunt(width)
    for width in (4,6):
        translated(width)
    for width in (4,6,8):
        coherent_pair(width)
    hostile()
    midpoint()
    actual(4,11)
    actual(6,45)
