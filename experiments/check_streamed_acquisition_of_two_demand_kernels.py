"""Flat signed ternaries in. Both affine trials and actual extensions out."""
from hashlib import sha256

import numpy as np

from check_both_alignments_on_dense_signed_placements import extend
from check_common_zeros_against_four_numbered_demand_rows import banks, paper
from dense_checks_on_numbered_demand_intervals import Dense, checks, columns
from joint_cover_on_reindexed_demand_checks import assignment, solve
from two_numbered_demand_kernels_from_signed_streams import extreme, from_clauses


def clauses(p):
    yield np.asarray(p.header,dtype=np.int32)
    start = p.start
    for q, seq, _ in p.packets:
        _, raw, private, names = paper(q,len(seq))
        table = np.zeros(max(max(private),max(names))+1,dtype=np.int32)
        table[3], table[names] = 3, seq
        table[private] = start+np.arange(len(private))
        yield table[abs(raw)]*np.sign(raw)
        start += len(private)
    for group,side in zip(p.pools,p.swaps,strict=True):
        raw, interior = banks(side,0)
        table = np.zeros(137+len(interior),dtype=np.int32)
        table[3], table[4:137] = 3,[p.mask[j] for j in group]
        table[137:] = start+np.arange(len(interior))
        yield table[abs(raw)]*np.sign(raw)
        start += len(interior)


def buffers(p,digest):
    """Break every producer boundary. Scramble literal order after the header."""
    n = len(p.header)
    step = max(n+1,278111)
    rows = np.empty((step,3),dtype=np.int32)
    offset = 0
    for chunk in clauses(p):
        digest.update(chunk.astype("<i4",copy=False))
        while len(chunk):
            take = min(len(chunk),step-offset)
            rows[offset:offset+take] = chunk[:take]
            offset += take
            chunk = chunk[take:]
            if offset==step:
                rows[n::2] = rows[n::2,::-1].copy()
                yield rows
                offset = n = 0
    if offset:
        yield rows[:offset]


def actual(matrix, sign, expected, seed=618274):
    p = Dense(matrix,sign,seed)
    log, h = {}, sha256()
    got = from_clauses(buffers(p,h),log)
    print("stream",sign,h.hexdigest(),log,flush=True)
    for mark,a in enumerate(got):
        assert a.certified_partition and len(a.groups)==len(p.pools)
        assert a.centered == (sign!=mark)
        if not a.centered:
            d = extreme(a,243)
            assert d is not None
            _, cost = extend(p,mark,assignment(a.groups,d))
            assert cost == log["clauses"]
    a = got[1-sign]
    ans = solve(a.checks,len(a.groups))
    print("projective",ans.dimensions,ans.uncovered,a.groups[0][:3],flush=True)
    assert ans.uncovered==expected
    if ans.excess is not None:
        word = assignment(a.groups,ans.excess)
        _,cost = extend(p,1-sign,word)
        assert cost == log["clauses"]
    return got


def main():
    for sign in (0,1):
        actual({3:[(1,1)],5:[(1,1)]},sign,1,seed=2)
        actual({3:[(1,1,0)],5:[(1,1,0)]},sign,22,seed=25)
        actual({3:[(1,0)],5:[(0,1)]},sign,1,seed=9)
        for swap in (1,2):
            pairs = columns()
            pairs[5][0],pairs[5][swap] = pairs[5][swap],pairs[5][0]
            actual({q:checks(q,v) for q,v in pairs.items()},sign,int(swap==2))


if __name__=="__main__":
    main()
