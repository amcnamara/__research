"""Exhaust the small kernels and compare the input-only decision with literal completions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from check_bond_port_support_on_closed_additions import cycle_of_rigid_pieces
from check_root_support_on_mixed_quaternary_additions import conserved_rows, permutation_matrix
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from learning_quaternary_witness_codes import _native_lift
from reducing_all_closed_quaternary_additions import AllClosedQuaternaryLaw, CROSSED, additive_noise
from root_support_on_mixed_quaternary_additions import DIGITS, parallel, series, point


def signature(table):
    return tuple(sum(1<<y for y in DIGITS if row[y]) for row in table)


def is_small_shape(rows):
    size = sum(row.bit_count() for row in rows)
    return size>8 or (size in (4,8) and all(row.bit_count()==size//4 for row in rows)
                      and all(sum((row>>y)&1 for row in rows)==size//4 for y in DIGITS))


def shapes():
    fs = list(permutations(DIGITS))
    perms = {tuple(1<<k for k in p) for p in fs}
    small = perms | {tuple(x|y for x,y in zip(f,g)) for f,g in combinations(perms,2)
                     if all(not (x&y) for x,y in zip(f,g))}
    stats = Counter()
    digits = {i:tuple(x for x in DIGITS if i>>x&1) for i in range(16)}
    shifts = {(i,j):sum(1<<z for z in {(x+y)%4 for x in digits[i] for y in digits[j]})
              for i in range(16) for j in range(16)}
    for a,b in product(small,repeat=2):
        direct = [0]*4
        parallel_rows = [0]*4
        for x in DIGITS:
            for y in digits[a[x]]:
                direct[x] |= b[y]
            for y in DIGITS:
                parallel_rows[(x+y)%4] |= shifts[a[x],b[y]]
        assert is_small_shape(direct) and is_small_shape(parallel_rows)
        stats["support products"] += 2
    signs = [p for p in fs if p not in CROSSED]
    for mask in range(1,1<<len(signs)):
        records = [s for i,s in enumerate(signs) if mask>>i&1]
        rows = tuple(sum(1<<y for y in {s[x] for s in records}) for x in DIGITS)
        if any(all(rows[x]>>p[x]&1 for x in DIGITS) for p in CROSSED):
            continue
        table = tuple(tuple(F((row>>y)&1,row.bit_count()) for y in DIGITS) for row in rows)
        if is_small_shape(rows):
            assert additive_noise(table) is not None
        stats["rigid supports of size "+str(sum(row.bit_count() for row in rows))] += 1
    return stats


def invariant(table):
    rows = signature(table)
    assert is_small_shape(rows)
    if sum(row.bit_count() for row in rows)==8 and len(set(rows))==2:
        assert len({abs(2*x-1) for row in table for x in row if x})==1
    if not any(all(table[x][p[x]] for x in DIGITS) for p in CROSSED):
        assert additive_noise(table) is not None


def weighted():
    rng = Random(281184)
    perms = tuple(permutations(DIGITS))
    laws = [permutation_matrix(p) for p in perms]
    for f,g in product(laws,repeat=2):
        invariant(parallel(f,g))
    pool = laws.copy()
    for offset in (1,2):
        for p,q in product(perms,repeat=2):
            pool.append(tuple(tuple((F(3,4) if q[y]==p[x] else F(1,4) if q[y]==(p[x]+offset)%4 else F(0))
                                    for y in DIGITS) for x in DIGITS))
    for table in pool:
        invariant(table)
    for _ in range(1800):
        a,b = rng.choices(pool,k=2)
        op = rng.choice((0,1))
        result = parallel(a,b) if op else series(a,point(rng.randrange(4)),b)
        invariant(result)
        if len(pool)<1450:
            pool.append(result)
    bad = tuple(tuple((F(3,4) if x==y else F(1,4)) if x%2==y%2==0 else
                      (F(2,3) if x==y else F(1,3)) if x%2==y%2==1 else F(0)
                      for y in DIGITS) for x in DIGITS)
    assert not additive_noise(bad) and not any(all(bad[x][p[x]] for x in DIGITS) for p in CROSSED)
    return len(laws)**2,24+2*24**2,1800


def literal():
    rng = Random(28485)
    stats = Counter()
    for n in (4,6,8):
        edges = cycle_matching(n)
        for rep in range(8):
            rows = (conserved_rows(edges,rep) if rep<3 else
                    make_rows(edges,{e for e in range(len(edges)) if rng.getrandbits(1)},rng,general=True))
            cert = AllClosedQuaternaryLaw(rows)
            law = cert.law
            solutions = [word for seed in product(DIGITS,repeat=len(law.chords))
                         if (word:=law.tree_trial(seed)) is not None]
            stats["fair chord seeds"] += 4**len(law.chords)
            assert cert.nonempty==bool(solutions)
            witness = cert.witness()
            assert (witness is None)==(not solutions)
            if solutions:
                assert not loss(literal_masks(rows),witness)
                stats["deterministic named witnesses"] += 1
                if n==4:
                    for decorated in (False,True):
                        anchor,_,blocks = print_native(rows,decorated)
                        for readout in (0,1):
                            full = _native_lift(blocks,rows,witness,anchor,readout,decorated)
                            masks = literal_masks(row for block in blocks for row in block)
                            assert not loss(masks,full)
                            stats["native rows"] += len(masks)
            for _ in range(56):
                sites = rng.sample(list(cert.ends),rng.randrange(len(edges)+1))
                if solutions and rng.randrange(2):
                    source = rng.choice(solutions)
                    pins = {e:source[e] for e in sites}
                else:
                    pins = {e:rng.randrange(4) for e in sites}
                possible = any(all(solution[e]==x for e,x in pins.items()) for solution in solutions)
                assert cert.feasible(pins)==possible
                stats["pin tests"] += 1
            if n==4 and rep==3:
                for digits in product(DIGITS,repeat=len(cert.ends)):
                    assignment = dict(zip(cert.ends,digits))
                    assert cert.feasible(assignment)==(assignment in solutions)
                    stats["complete pin tests"] += 1
    for n in (12,24):
        edges = cycle_matching(n)
        rows = make_rows(edges,set(range(len(edges))),rng,general=True)
        cert = AllClosedQuaternaryLaw(rows)
        word = cert.witness()
        assert word is not None and not loss(literal_masks(rows),word)
        stats["growing witnessed packets"] += n
    rows = cycle_of_rigid_pieces(3,rng)
    cert = AllClosedQuaternaryLaw(rows)
    final,links = next(cert.reduced())
    assert len(final)==1 and not links and next(iter(final.values()))[0]==F(1,4)
    assert not loss(literal_masks(rows),cert.draw(rng))
    stats["stochastic rigid print rows"] = len(rows)
    return stats


if __name__=="__main__":
    print("All support products and rigid unions:",shapes(),flush=True)
    print("Parallel permutation pairs, weighted frames and mixed compositions:",weighted(),flush=True)
    print("Original decision, named scoring and pin controls:",literal())
