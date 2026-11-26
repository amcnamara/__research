"""Exterior contraction inequalities, variable fusion, and pivot-stratified sign probabilities."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from paired_grassmann_weights import (direct, histogram, inj, p, rank,
                                     subspaces)


def coordinate_masks(dim, degree):
    return [sum(1 << i for i in ids) for ids in combinations(range(dim), degree)]


def exterior_hist(dim, degree):
    masks = coordinate_masks(dim,degree)
    counts = Counter()
    for rows in subspaces(dim,degree):
        columns = [sum((row >> i & 1) << j for j,row in enumerate(rows)) for i in range(dim)]
        word = 0
        for j,mask in enumerate(masks):
            if rank([c for i,c in enumerate(columns) if mask >> i & 1]) == degree:
                word |= 1 << j
        counts[word] += inj(degree,degree)
    return counts


def check_contractions():
    total = 0
    for dim, degree in ((4,2),(4,3)):
        old, new = (coordinate_masks(dim,k) for k in (degree,degree-1))
        pos = {v:i for i,v in enumerate(new)}
        old_hist = exterior_hist(dim,degree)
        new_hist = exterior_hist(dim,degree-1)
        def normalized(data,hist,k):
            return Fraction(sum(v for u,v in hist.items() if (u & data).bit_count()%2),
                            1 << (dim*k)) / p(k)
        for data in range(1 << len(old)):
            bound = normalized(data,old_hist,degree)
            for axis in range(1, 1 << dim):
                target = 0
                for j, mask in enumerate(old):
                    if not (data >> j & 1):
                        continue
                    for i in range(dim):
                        if (mask & axis) >> i & 1:
                            target ^= 1 << pos[mask ^ (1 << i)]
                assert bound >= normalized(target,new_hist,degree-1)
                total += 1
    return total


def check_fusion():
    number = 0
    for h in range(1, 11):
        for word in product(range(2),repeat=h):
            selected = [i+v for i,v in enumerate(word)]
            nonzero = len(set(selected)) == h and all(i in selected for i in range(1,h))
            assert nonzero == (len(set(word)) == 1)
            if nonzero:
                assert (h in selected) == bool(word[0])
            number += 1
    return number


def check_strata():
    rng = Random(4288)
    count = 0
    for n,k in ((2,1),(2,2),(3,1),(3,2)):
        h = histogram(n)
        totals = Counter()
        for j in range(k+1):
            for kernel in subspaces(n,j):
                P = [(x & -x).bit_length()-1 for x in kernel]
                J = [i for i in range(n) if i not in P]
                A = [0]*n
                for r,i in enumerate(J):
                    A[i] = 1 << r
                for v,i in zip(kernel,P):
                    A[i] = sum(((v >> a)&1) << r for r,a in enumerate(J))
                assert rank(A) == n-j
                for B in product(range(1 << n),repeat=n):
                    sign_mask = 0
                    for m in range(1 << n):
                        if m.bit_count() > k:
                            continue
                        cols = [B[i] if (m >> i & 1) else a for i,a in enumerate(A)]
                        deleted = [r for r,i in enumerate(J) if not (m >> i & 1)]
                        kept = [c for i,c in enumerate(cols) if i in P or (m >> i & 1)]
                        reduced = [sum((c >> a & 1) << rr for rr,a in enumerate(
                                   [idx for idx in range(n) if idx not in deleted])) for c in kept]
                        assert (rank(cols) == n) == (rank(reduced) == len(kept))
                        if rank(reduced) == len(kept):
                            sign_mask |= 1 << m
                    totals[sign_mask] += inj(n,n-j)
        for _ in range(12):
            word = sum(rng.randrange(2) << m for m in range(1 << n) if m.bit_count() <= k)
            assert direct(totals,n,word) == direct(h,n,word)
            count += 1
    return count


if __name__ == '__main__':
    print(f'{check_contractions()} exterior contractions, {check_fusion()} fusion inputs, '
          f'{check_strata()} complete kernel-stratified comparisons')
