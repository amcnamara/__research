"""Consecutive rotations of a common old measurement, with true signed scores."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import partial
from itertools import combinations, product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    circuit, make_source, parity, rename, relabel, satisfied,
)
from what_the_joint_masks_of_reprinted_root_measurements_reveal import (
    CHANGES, score, sign,
)


def report(bits, t):
    return (bits[:t], bits[-t:], tuple(sorted(bits[i:i+t+1] for i in range(len(bits)-t))))


def mask_reports(bits, t):
    n = len(bits)
    both = []
    for i in range(n):
        col = tuple(bits[(i+j)%n] for j in range(t+1))
        both.append((col, tuple(c ^ bits[i] for c in col)))
    return bits[:t], bits[-t:], tuple(sorted(both))


def swaps(bits, t):
    # All four boundaries include the t-site matching context at their start.
    n = len(bits)
    by_tag = defaultdict(list)
    for i in range(n-t+1):
        by_tag[bits[i:i+t]].append(i)
    pairs = [p for ids in by_tag.values() for p in combinations(ids,2)]
    for i,k in pairs:
        for j,l in pairs:
            if not (j-i>t and k-j>t and l-k>t):
                continue
            p = bits[i:j]
            q = bits[j:k]
            r = bits[k:l]
            other = bits[:i]+r+q+p+bits[l:]
            yield (i,j,k,l), (p,q,r), other


def alternating(bits):
    return sum(bits[1::2]) % 2


def edges():
    cnt, descent, exchanges = 0,0,0
    example = None
    for n,t in ((9,1), (12,2), (14,3)):
        for u in product(range(2),repeat=n):
            for (i,j,k,l), (p,q,r), v in swaps(u,t):
                assert report(u,t) == report(v,t)
                assert mask_reports(u,t) == mask_reports(v,t)
                cnt += 1
                if u[i+t] == 1 and u[k+t] == 0:
                    assert v < u
                    descent += 1
                if len(p)%2 == len(r)%2 == 1 and not len(q)%2:
                    assert alternating(u) ^ alternating(v) == (sum(p)+sum(r))%2
                    if alternating(u) != alternating(v):
                        exchanges += 1
                        if not example and p[:t] != q[:t]:
                            example = (t,u,v,i,j,k,l)
    print('overlaps, descending, opposite, example',cnt,descent,exchanges,example)
    assert example


def overlap_moments():
    # Starts on the first and second independent intervals may overlap.
    for t in (1,2,3,4):
        M = 2*t
        pairs = tuple(product(range(t),repeat=2))
        counts = Counter()
        for bits in product(range(2),repeat=2*M):
            left, right = bits[:M], bits[M:]
            good = [(i,j) for i,j in pairs if left[i:i+t] == right[j:j+t]]
            for p in product(good,repeat=2):
                counts[p] += 1
        for (i,j),(k,l) in product(pairs,repeat=2):
            rank = t+abs(i-k) if i-k == j-l else 2*t
            assert counts[(i,j),(k,l)] == 1 << (2*M-rank)
        print('overlap equations',t, len(counts))


def exact(n,t,adaptive):
    classes = defaultdict(list)
    fine = {}
    for raw in range(1 << n):
        u = tuple(raw>>j & 1 for j in range(n))
        label = report(u,t)
        classes[label].append(raw)
        both = mask_reports(u,t)
        assert fine.setdefault(both,label) == label
    assert len(fine) == len(classes)
    A = sum(1<<(j) for j in range(1,n,2))
    size = 1<<n
    coeff = sum(abs(sum(sign(x & A) for x in c)) for c in classes.values())
    G = F(len(classes),size)
    print('length, context, guess, alternating', n,t,G,F(coeff,size))
    if not adaptive:
        return
    # Average over all public alias flips, granting all true aliases to the scorer.
    table = [0]*size
    best = [0]*size
    projection = F()
    for cl in classes.values():
        for a in range(size):
            signs = [sign(x & a) for x in cl]
            total = sum(signs)
            table[a] += abs(total)
            projection += F(total**2, len(cl))
            if abs(total) == len(cl):
                best[a] += len(cl)
            else:
                best[a] += max(sum(abs(sum(h for h,x in zip(signs,cl) if x>>j&1==b))
                                   for b in range(2)) for j in range(n))
    assert projection / size**2 == G
    assert F(sum(z*z for z in table),size**3) <= G
    assert F(sum(z*z for z in best),size**3) <= G*(n+1)


def before_labeling():
    # Branching does not imply a second compatible row.
    assert [u for u in product(range(2),repeat=3) if
            report(u,1)==report((0,0,1),1)] == [(0,0,1)]
    edges()
    overlap_moments()
    for n in (8,12):
        for t in range(1,6):
            exact(n,t,n <= 8)


def full_pair(source):
    f, word = circuit(400,source=source)
    n, raw = f.full()
    column, rows = rename(n, raw, Random(847))
    a,b = (relabel(w,column) for w in f.pair(word))
    assert a != b and satisfied(rows,a,b)
    change = sum(((a^b)>>(abs(column[f.tags[i,i]])-1)&1)<<i for i in range(8))
    return n,len(rows),change


def aligned(literal):
    x = 10
    _,_,base,_ = make_source(x)
    tags, values = [],[]
    for u in (2,4):
        seq = tuple(u>>i & 1 for i in range(4))
        tags.append(mask_reports(seq,1))
        for j in range(2):
            r = (u >> j) | ((u & ((1<<j)-1)) << (4-j))
            source = partial(make_source,x,first_row_delta=r<<1,second_row_delta=(r^u)<<1)
            old,word,z,_ = source()
            assert satisfied(old,word,word)
            assert z == (base ^ parity(u&x))
            change = CHANGES[z&7]
            assert score(change,base&1)==F(sign(u&x),8)
            values.append(score(change,base&1))
            if literal:
                assert full_pair(source)==(1110940,4614867,change)
            print('u, shift, displacements, address, physical, gain',u,j,r,u^r,z,
                  change,values[-1],flush=True)
    assert tags[0]==tags[1]
    assert values==[F(-1,8),F(-1,8),F(1,8),F(1,8)]


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    aligned(parser.parse_args().literal)
    before_labeling()
