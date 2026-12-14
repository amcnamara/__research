"""A finite restriction to actual token and site columns, records first.

Each affine mask is on 158 free binary parameters and a constant. The
numbered syndrome tensor itself is not materialized. The verifier alone
knows which affine mask names a literal. Every first site hit is a record.
"""
from itertools import combinations
from random import Random

from check_both_alignments_on_dense_signed_placements import extend
from check_common_zeros_against_four_numbered_demand_rows import banks
from dense_checks_on_numbered_demand_intervals import Dense
from joint_cover_on_reindexed_demand_checks import assignment, solve
from relative_indexing_of_numbered_common_zero_kernels import align
from two_common_kernels_on_the_numbered_cubic_syndrome import index
from two_numbered_demand_kernels_from_signed_streams import extreme


def masks(p,seed):
    rng = Random(seed)
    x = {j:rng.getrandbits(159) for j in p.ids}
    letters = list(x.values())
    first = {}
    log = {}
    for j,f in x.items():
        first[f] = j,1
        first[f^1] = j,0

    def records():
        for pool,side in zip(p.pools,p.swaps,strict=True):
            for polarity in (side,1-side):
                target = [x[p.ids[j]] ^ int(p.mask[j]<0) ^ (1-polarity) for j in pool]
                rows = []
                for _ in range(60):
                    row = [rng.getrandbits(159) for i in range(132)]
                    v = row[0]
                    for leaf in row[1:]:
                        # Four disjoint-prefix ternaries. Same three active
                        # masks up to the ordering of the seven records.
                        yield from (v,leaf,1^v^leaf,0,0,0,0)*4
                        v ^= leaf
                        letters.append(v)
                    row.append(v^1)
                    letters.extend(row)
                    rows.append(row)
                    yield from (v,v^1,0,0,0,0,0)*2
                    for f,u in zip(row,target,strict=True):
                        yield from (f,f^u,u^1,0,0,0,0)
                for left,right in combinations(rows,2):
                    for a,b in zip(left,right,strict=True):
                        yield from (a,b,1^a^b,0,0,0,0)

    def forms():
        for i,a in enumerate(records()):
            if a in first:
                log.setdefault(first[a][0],(i,first[a][1]))
            yield a
        log["records"] = i+1
        for a in letters:
            yield a
            yield a^1
        log["total"] = i+1+2*len(letters)
    return forms(), log


def transport(fields,chart):
    result = {3:[],5:[]}
    for q,rows in fields.items():
        for row in rows:
            shift = row.get((),0)
            out = {}
            for k,v in row.items():
                if k:
                    i,b = chart[k[0]]
                    out[i,] = v*(2*b-1)%q
                    shift += v*(1-b)
            out[()] = shift%q
            result[q].append(out)
    return result


def check():
    p = Dense({3:[(1,1,0)],5:[(1,1,0)]},1,seed=25)
    forms, log = masks(p,992751)
    groups = index(forms)
    total = log.pop("total")
    seen = log.pop("records")
    assert seen==sum(7*len(banks(s,0)[0]) for s in p.swaps)
    assert total==seen+2*len(p.ids)+2*len(p.pools)*120*264
    assert len(groups)==3 and set(log)==set(p.ids)
    assert {x for g in groups for x,_ in g}=={i for i,b in log.values()}
    assert all(i<seen for i,b in log.values())
    print("retained",total,seen,"first records",len(log),sum(1-b for i,b in log.values()))
    for mark in (1,0):
        fields = transport(p.numbered(mark,{}),log)
        a = align(fields,partition=groups)
        assert a.centered == (mark==0)
        if mark==1:
            excess = extreme(a,9)
        else:
            r = solve(a.checks,3)
            assert r.uncovered == 22
            excess = r.excess
        chosen = assignment(groups,excess)
        raw = {j:chosen[i]^(1-b) for j,(i,b) in log.items()}
        word,count = extend(p,mark,raw)
        assert count==1888038
        print("signed counts",excess)


if __name__=="__main__":
    check()
