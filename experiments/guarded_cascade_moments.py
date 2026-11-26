"""Affine sections in directed guard cascades, with exact finite moment-span checks."""

from itertools import combinations
from random import Random
from quadratic_pair_dichotomy import bits, parity, rank
from singer_sat_interfaces import linear, kernel
from framed_schur_targets import inverse_rhs


def monomials(n, k):
    return [sum(1 << i for i in t) for j in range(min(n,k)+1) for t in combinations(range(n),j)]


def feature(x, terms):
    return sum(int((x&m)==m) << j for j,m in enumerate(terms))


def representatives(words, terms):
    basis = {}
    kept = []
    for x in words:
        v = feature(x,terms)
        while v and (p:=v.bit_length()-1) in basis:
            v ^= basis[p]
        if v:
            basis[v.bit_length()-1] = v
            kept.append(x)
    return kept


def sections(rows, active):
    sites = list(bits(active))
    base = [sum(((rows[i] >> j) & 1) << h for h,j in enumerate(sites)) for i in sites]
    a = base[:]
    for j in range(len(a)):
        prefix = [x & ((1 << (j+1))-1) for x in a[:j+1]]
        if inverse_rhs(prefix,[0]*(j+1)) is None:
            a[j] ^= 1 << j
    inverse = inverse_rhs(a,[1 << j for j in range(len(a))])
    assert inverse is not None
    return sites,inverse


def valid(rows, marks, x):
    return not any(parity(rows[i]&x) ^ ((marks >> i)&1) for i in bits(x))


def cascade(blocks, k):
    n = 0
    saved = [0]
    for rows, drivers, fixed in blocks:
        width = len(rows)
        local_terms = monomials(width,k)
        extensions = []
        for old in saved:
            marks = fixed ^ sum(parity(g&old) << i for i,g in enumerate(drivers))
            values = (x for x in range(1 << width) if valid(rows,marks,x))
            local = representatives(values,local_terms)
            extensions.extend(old | (x << n) for x in local)
        n += width
        saved = representatives(extensions,monomials(n,k))
    return saved


def main():
    rng = Random(125873)
    total = local_maps = obstructions = 0
    for _ in range(32):
        blocks, full, offset, n = [], [], 0, 0
        for width in (3,2,3):
            rows = [rng.randrange(1 << width) for _ in range(width)]
            drivers = [rng.randrange(1 << n) for _ in range(width)]
            m = rng.randrange(1 << width)
            blocks.append((rows,drivers,m))
            full.extend((r << n)|g for r,g in zip(rows,drivers))
            offset |= m << n
            n += width
        words = [x for x in range(1 << n) if valid(full,offset,x)]
        for k in (1,2,3):
            terms = monomials(n,k)
            saved = cascade(blocks,k)
            assert set(saved) <= set(words)
            assert len(saved)==rank([feature(w,terms) for w in words])
            total += 1
        rows,drivers,m = blocks[-1]
        for old in range(4):
            orig = m ^ sum(parity(d&old) << j for j,d in enumerate(drivers))
            for w in range(1 << len(rows)):
                if not valid(rows,orig,w):
                    continue
                sites,inverse = sections(rows,w)
                for new in range(1 << (n-len(rows))):
                    marks = m ^ sum(parity(d&new) << j for j,d in enumerate(drivers))
                    delta = sum(((marks^orig)>>j & 1) << h for h,j in enumerate(sites))
                    word = w ^ sum(parity(row&delta) << j for row,j in zip(inverse,sites))
                    assert valid(rows,marks,word)
                    local_maps += 1
    for k,b in ((1,8),(2,4),(3,3)):
        words = [0]
        for j in range(k):
            words = [w | u for w in words for u in [0]+[1 << (j*b+i) for i in range(b)]]
        for w in words:
            if w.bit_count()==k:
                assert sum((v&w)==w for v in words)==1
                obstructions += 1
    print(total,'full moment spans;', local_maps,'directed affine-section evaluations;',
          obstructions,'necessary actual representatives on tournament products')


if __name__ == '__main__':
    main()
