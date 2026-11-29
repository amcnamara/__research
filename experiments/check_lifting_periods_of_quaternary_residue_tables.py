"""Exhaust original residues and ranks, a forced native cascade, and a marked Fourier obstruction."""

from collections import Counter
from itertools import combinations, product
from random import Random

from boolean_formulas_in_one_quaternary_tree import SWAP
from check_boolean_formulas_in_one_quaternary_tree import native_scores, score
from learning_quaternary_witness_codes import QuaternaryGroup, QuaternarySubgroup
from lifting_periods_of_quaternary_residue_tables import PeriodicForestLaw, PeriodicResidueLaw, _Option, _split
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from solving_one_quaternary_tree_with_shared_leaf_labels import tree_boundaries


def normal_forms():
    rng = Random(8529)
    tests = 0
    for dimension in range(1,5):
        group = QuaternaryGroup(dimension)
        for _ in range(20):
            subgroup = QuaternarySubgroup(group,[rng.randrange(group.N) for _ in range(rng.randrange(7))])
            representatives = {subgroup.normal_form(x) for x in range(group.N)}
            assert len(representatives)*subgroup.size == group.N
            for word in range(group.N):
                rep = subgroup.normal_form(word)
                assert subgroup.contains(group.subtract(word,rep)) and subgroup.normal_form(rep) == rep
                tests += 1
    return tests


def exact_fibers():
    rng = Random(459)
    total = 0
    for dimension, n in ((1,3),(2,3),(3,4)):
        group = QuaternaryGroup(dimension)
        for rep in range(8):
            rows = [[rng.randrange(group.N) for _ in DIGITS] for _ in range(n)]
            if rep % 2 == 0:
                shift = rng.randrange(group.N)
                a,b = rows[0][:2]
                twice = group.multiply(shift,shift)
                rows[0] = [a,group.multiply(a,twice),b,group.multiply(b,twice)]
            fibers = {}
            for digits in product(DIGITS,repeat=n):
                value = 0
                for row,d in zip(rows,digits):
                    value = group.multiply(value,row[d])
                fibers.setdefault(value,set()).add(digits)
            for target in range(group.N):
                blocks = [(0,1),*(tuple([j]) for j in range(2,n))] if rep%3 == 0 else None
                law = PeriodicResidueLaw(dimension,rows,target,blocks=blocks)
                assert law.count == len(fibers.get(target,()))
                assert {law.unrank(j) for j in range(law.count)} == fibers.get(target,set())
                total += law.count
    return total


def cascade(s, rng):
    labels = [s,0,1,s,2,s] + list(range(s))*4
    packet_count = len(labels)-2
    internal = list(range(s+1,s+packet_count))
    scopes = [(labels[0],labels[1],internal[0])]
    scopes.extend((internal[i-1],labels[i+1],internal[i]) for i in range(1,packet_count-1))
    scopes.append((internal[-1],labels[-2],labels[-1]))
    regs = tuple((2*i+1,2*i+2) for i in range(s+packet_count))
    last = 2*len(regs)
    rows = []
    for i,ports in enumerate(scopes):
        frames = [DIGITS]*3
        if i >= 5:
            frames[0] = SWAP
        # Last whole round reads every exterior z in swapped order. The root uses the last two.
        if i+1 >= 6+3*s:
            frames[1] = SWAP
        if i == packet_count-1:
            frames[2] = SWAP
        local = tuple(regs[e] for e in ports)
        (_,packet),last = signed_packet(local,(0,1,2),frames,last)
        rows.extend(tuple(rng.sample(row,3)) for row in packet)
    rng.shuffle(rows)
    return tuple(rows),last


def native_cascades():
    rng = Random(537)
    reports = []
    native = 0
    for s in (4,12,36):
        rows,width = cascade(s,rng)
        law = PeriodicForestLaw(rows,names=width+2)
        actual_width = max(map(len, tree_boundaries(law)[-1].values()))
        assert actual_width == s and len(law.roots) == 4*s
        assert law.residual.subgroup.size == 4**(4*s) and law.residual.quotient_size == 1
        assert len(law.residual.steps) >= 4*s and law.count == 4**(s+1)
        empty = QuaternarySubgroup(law.residual.group)
        start = [i for i,row in enumerate(law.residual.rows)
                 if _split(empty,[_Option(d,value) for d,value in enumerate(row)])]
        assert len(start) == 1
        targets = [0,law.count-1,rng.randrange(law.count)]
        if s == 4:
            targets = range(law.count)
        words = [law.unrank(j) for j in targets]
        assert len(set(words)) == len(words)
        assert all(not score(rows,w,width+2) for w in words)
        if s == 4:
            native += native_scores(rows,words[-1] & ((1<<width)-1),0)
        reports.append((s,len(rows),len(law.roots),len(law.residual.steps),law.count.bit_length()))
    return reports,native


def obstruction():
    checked = 0
    for r in range(2,10):
        tests = [(1^2,1)] + [(1<<i,(1<<(i+1))^1) for i in range(1,r)] + [(1<<r,1)]
        for omit in range(-1,len(tests)):
            spectral = [y for y in range(1<<(r+1)) if all(
                j == omit or not ((y&a).bit_count()%2 and (y&b).bit_count()%2)
                for j,(a,b) in enumerate(tests)
            )]
            assert all(1<<i in spectral for i in range(1,r+1))
            assert any(y&1 for y in spectral) == (omit >= 0)
            checked += 1
        if r == 3:
            group = QuaternaryGroup(r+1)
            rows = [[z << (r+1) for z in (0,0,a,b)] for a,b in tests]
            for subset_size in range(1,len(tests)+1):
                for ids in combinations(range(len(tests)),subset_size):
                    fixed = [rows[i] for i in ids]
                    law = PeriodicResidueLaw(r+1,fixed,0,blocks=[range(len(ids))])
                    assert law.subgroup.size == (2 if subset_size == len(tests) else 1)
    return checked


if __name__ == "__main__":
    print("canonical subgroup representatives, original atoms across fibers",normal_forms(),exact_fibers(),flush=True)
    print("growing native leaf cuts, clause counts, roots, lifts, count bits; microscopic scores",native_cascades(),flush=True)
    print("whole-list and all single-deletion Fourier certificates",obstruction(),flush=True)
