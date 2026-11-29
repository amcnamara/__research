"""Check full-slice parameterizations, physical hard copies, and near-full raw sketch ranks."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from constructing_high_rank_clause_search_sketches import odd_power_sketch
from honest_parity_restrictions_for_clause_search import sample_partial_solution
from masked_linear_sketches_with_all_wires_exposed import bridge_source, row_basis
from polynomial_readouts_for_failed_clause_search import degree_of


def syndrome(rows, word):
    return sum(((word & row).bit_count() & 1)<<j for j,row in enumerate(rows))


def passed(clause, word):
    return any((word>>(abs(v)-1)&1)==(v>0) for v in clause)


def corners():
    return [tuple(-(i+1) if mask>>i&1 else i+1 for i in range(3)) for mask in range(8)]


def guarded_word(pads, old_n, selected, field_mask, old, free_new, decorated, hard):
    q = 3
    raw_bits = old & ((1<<q)-1)
    for j,(seed,guard) in enumerate(pads):
        raw_bits |= (((old>>selected[j])^(field_mask>>j))&1) << (seed-1)
        raw_bits |= (1 if hard else free_new>>j&1) << (guard-1)
    if decorated is None:
        return raw_bits
    new_q = q+2*len(pads)
    word = raw_bits | ((old>>q)<<new_q)
    start = old_n+2*len(pads)
    step = 13 if decorated else 10
    if not hard:
        return word | ((free_new>>len(pads))<<start)
    root = old>>q&1
    for i in range(len(pads)):
        offset = start+i*step
        for rel in (0,0,1):
            word |= ((root^rel)|6)<<offset
            offset += 3
            if decorated:
                word |= (1^root)<<offset
                offset += 1
    return word


def all_slices(stats):
    core = corners()
    extended, seeds, guards = bridge_source(core,4)
    pads = list(zip(seeds,guards))
    a_rows = [7,11]
    rng = Random(88731)
    for mode in ("source","bare","decorated"):
        dec = None if mode=="source" else mode=="decorated"
        if dec is None:
            n,total,before,after = 3,11,[[r] for r in core],[[r] for r in extended]
        else:
            _,n,before = print_native(core,dec)
            _,total,after = print_native(extended,dec)
        chosen = [0,1,2,n-1]
        old_pos = list(range(3))+list(range(11,n+8))
        sketch = []
        for mask in a_rows:
            row = 0
            for j in range(4):
                if mask>>j&1:
                    row ^= (1<<(seeds[j]-1)) | (1<<old_pos[chosen[j]])
            sketch.append(row)
        assert len(row_basis(sketch))==2
        extras = total-n-4
        if dec is None:
            seen = set()
            for old, y, rest in product(range(1<<n),range(16),range(1<<extras)):
                actual = guarded_word(pads,n,chosen,y,old,rest,dec,False)
                assert syndrome(sketch,actual)==syndrome(a_rows,y)
                seen.add(actual)
            assert len(seen)==1<<total
            stats["complete bijective raw slice words"] += len(seen)
        for y in range(16):
            beta = syndrome(a_rows,y)
            for _ in range(8):
                word = rng.getrandbits(n)
                hard = guarded_word(pads,n,chosen,y,word,0,dec,True)
                assert syndrome(sketch,hard)==beta
                for i,group in enumerate(after):
                    for j,c in enumerate(group):
                        assert passed(c,hard) == (passed(before[i][j],word) if i<len(core) else True)
                        stats["literal hard-copy source or native rows"] += 1
            # An arbitrary small coordinate face inside the larger full slice.
            dimension = 7
            free_sites = rng.sample(range(n+extras),dimension)
            fixed = rng.getrandbits(n+extras)
            expanded = [fixed]
            for j in free_sites:
                expanded += [v^(1<<j) for v in expanded]
            words = [guarded_word(pads,n,chosen,y,v & ((1<<n)-1),v>>n,dec,False) for v in expanded]
            assert all(syndrome(sketch,v)==beta for v in words)
            for p,d in product((2,3,5),(1,2,3)):
                terms = [(rng.randrange(1,p),sum(1<<j for j in rng.sample(range(total),rng.randint(1,d))))
                         for _ in range(7)]
                values = [sum(c for c,m in terms if word & m==m)%p for word in words]
                assert degree_of(values,p)<=d
                stats["prime-field polynomial values on full mask slices"] += len(values)


def near_full_raw(stats):
    rng = Random(77141)
    core = corners()
    q = 3
    for rho in (Fraction(1,2),Fraction(1,4),Fraction(1,8),Fraction(1,16)):
        seeds = 2*ceil(8*q/rho)
        per_guard = ceil(16/rho)
        groups = ceil(seeds/(2*per_guard))
        total = q+seeds+groups
        rank = total-int(rho*total)
        rows, distance = odd_power_sketch(seeds,seeds-rank)
        assert len(row_basis(rows))==rank and distance>=3
        tails = []
        old_guard = 1
        for group in range(groups):
            guard = q+seeds+group+1
            start,end = 2*per_guard*group,min(seeds,2*per_guard*(group+1))
            tails.extend((guard,q+i+1,q+i+2) for i in range(start,end,2))
            tails.append((old_guard,guard,q+start+1))
            old_guard = guard
        repeats = 1+ceil(10*len(tails)/len(core))
        source = core*repeats+tails
        assert all(len(set(row))==3 for row in tails)
        assert 32*repeats>3*len(source)
        for _ in range(10):
            beta = rng.getrandbits(rank)
            rhs = [1-2*(beta>>i&1) for i in range(rank)]
            y = sample_partial_solution(seeds,rows,rhs,range(rank),rng)
            for old in range(1<<q):
                paired = sum((old>>(i%q)&1)<<i for i in range(seeds))
                word = old | ((y^paired)<<q) | (((1<<groups)-1)<<(q+seeds))
                assert syndrome(rows,((word>>q)&((1<<seeds)-1))^paired)==beta
                assert sum(not passed(c,word) for c in source)==repeats
                stats["sampled near-full-rank printed raw clauses"] += len(source)
            stats["solved exact-rank raw sketch answers"] += 1


def main():
    stats = Counter()
    all_slices(stats)
    near_full_raw(stats)
    for key,value in stats.items():
        print(value,key)


if __name__=="__main__":
    main()
