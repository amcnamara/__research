"""Exact scoring for the clone deficit, odd-parity reuse, and the registered host."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from critical_size_clause_tables_and_small_boundary_moments import critical_rows
from pricing_reused_hard_rows_on_the_untouched_regular_host import (
    UntouchedHostControl, clone_price, coherent_gain, loss, one_even_block, reuse_coset,
)


def words(n):
    return (dict(enumerate(x,1)) for x in product(range(2),repeat=n))


def clone_controls():
    rng = Random(38171)
    count = coherent = 0
    scopes = list(combinations(range(1,6),3))
    for rep in range(48):
        rows = [tuple(v*rng.choice((-1,1)) for v in rng.choice(scopes))
                for _ in range(12)]
        if rep==0:
            rows = [tuple(v*s for v,s in zip((1,2,3),signs))
                    for signs in product((-1,1),repeat=3)]
        costs = [loss(rows,w) for w in words(5)]
        word,gain = coherent_gain(rows)
        assert len(rows)-8*loss(rows,word)==gain
        assert (gain==0)==(len(set(costs))==1)
        _,needed,capacity = clone_price(rows,101,3,1500)
        assert needed==3*101**5*gain
        if gain:
            assert needed>capacity
        count += len(costs)
    base = [(1,2,3),(-1,-2,3),(1,-3,4),(-2,-3,-4)]
    for p,copies in ((3,1),(3,2),(5,2)):
        rows = list(critical_rows(base,p,copies))
        assert len(rows)==len({tuple(map(abs,r)) for r in rows})==len(base)*copies*p**5
        for w in words(4):
            clone = {}
            for v in {abs(lit) for row in rows for lit in row}:
                group = (v-1)//p**2
                clone[v] = w[1 if group==0 else 2+(group-1)%3]
            assert loss(rows,clone)==copies*p**5*loss(base,w)
            coherent += 1
    return count,coherent


def forest_controls():
    rng = Random(754901)
    direct = formulas = 0
    for F,n in (([(1,2,3)],7), ([(1,2,3),(3,4,5)],8),
                ([(1,2,3),(3,4,5),(1,6,7)],8),
                ([(1,2,3),(4,5,6)],8)):
        other = [s for s in combinations(range(1,n+1),3) if s not in F]
        choices = [w for w in words(n) if all(sum(w[v] for v in row)%2 for row in F)]
        for _ in range(32):
            paid = [tuple(v*rng.choice((-1,1)) for v in s)
                    for s in rng.sample(other,rng.randint(1,10))]
            rows = F+paid
            costs = [loss(rows,w) for w in choices]
            mean,gain,w = reuse_coset(rows,range(len(F)))
            assert mean==Fraction(sum(costs),len(choices))==Fraction(len(paid),8)
            assert (gain==0)==(len(set(costs))==1)
            assert loss(rows,w)<=mean-Fraction(gain,8)
            direct += len(costs)
            formulas += 1
    # A loose seven-cycle has incidence girth 14. All subsets of its rows are tested.
    ring = [(i+1,(i+1)%7+1,i+8) for i in range(7)]
    for free_mask in range(127):
        free = [j for j in range(7) if free_mask >> j & 1]
        rows = [r if j in free else tuple(v*rng.choice((-1,1)) for v in r)
                for j,r in enumerate(ring)]
        mean,gain,w = reuse_coset(rows,free)
        assert mean==Fraction(7-len(free),8) and gain>=1 and loss(rows,w)<mean
        formulas += 1
    # Transversal Latin-square triples make short cycles, while every pair stays linear.
    blocks = [(1,2,3),(4,5,6),(7,8,9)]
    latin = [(1+i,4+j,7+(i+j)%3) for i,j in product(range(3),repeat=2)]
    assert max(len(set(a)&set(b)) for a,b in combinations(blocks+latin,2))==1
    for mask in range(8):
        free = [j for j in range(3) if mask >> j & 1]
        rows = [r if j in free else tuple(v*rng.choice((-1,1)) for v in r)
                for j,r in enumerate(blocks+latin)]
        mean,gain,w = reuse_coset(rows,free)
        scores = [loss(rows,x) for x in words(9)
                  if all(sum(x[v] for v in blocks[j])%2 for j in free)]
        assert mean==Fraction(sum(scores),len(scores))==Fraction(len(rows)-len(free),8)
        assert gain and loss(rows,w)<mean
        formulas += 1
        direct += len(scores)
    return formulas,direct


def flat_control():
    # Two distinct paired projections select each odd pattern. Their exterior signs oppose.
    F = [(1,2,3),(4,5,6)]
    def make(v,i,x):
        return -v if x[i] else v
    paid = []
    for outside,x in zip((4,5,7,8),(p for p in product(range(2),repeat=3) if sum(p)%2)):
        paid.append((make(1,0,x),make(2,1,x),outside))
        paid.append((make(1,0,x),make(3,2,x),-outside))
    rows = F+paid
    assert len({frozenset(map(abs,r)) for r in rows})==10
    ways = Counter()
    for w in words(8):
        defects = sum(sum(w[v] for v in block)%2==0 for block in F)
        ways[defects,loss(rows,w)] += 1
    assert {score for k,score in ways if k==0}=={1}
    mean,gain,_ = reuse_coset(rows,(0,1))
    assert mean==1 and not gain
    avg,eligible,word = one_even_block(rows,(0,1))
    assert avg==1 and eligible and loss(rows,word)==0 and ways[1,0]>0
    # Independent gauges of exterior sites outside the retained matching preserve all the tests.
    for signs in product((-1,1),repeat=2):
        signed = [tuple(v*signs[abs(v)-7] if abs(v)>=7 else v for v in r) for r in rows]
        assert loss(signed,one_even_block(signed,(0,1))[2])==0
    return sum(ways.values()),ways[1,0]


def fixed_host(full):
    host = UntouchedHostControl()
    s,d = host.side,host.degree
    assert (s,d,host.old_count,host.quota)==(1156,272,85525504,64144128)
    assert len(host.hard_sites)==6*host.copies
    assert all(len(set(row))==d for row in host.neighbors)
    indegrees = Counter(v for ns in host.neighbors for v in ns)
    assert len(indegrees)==s and set(indegrees.values())=={d}
    assert len(host.slots)==len(set(host.slots))==d*d//4
    assert {(0,i) for i in range(d)} | {(i,0) for i in range(d)} <= set(host.slots)
    seen = {0}
    pending = [0]
    while pending:
        for v in host.neighbors[pending.pop()]:
            if v not in seen:
                seen.add(v)
                pending.append(v)
    assert len(seen)==s and all(i in row for i,row in enumerate(host.neighbors))
    internal = set()
    for mid,ns in enumerate(host.neighbors):
        if 1+s+mid in host.hard_sites:
            A = [j for j,a in enumerate(ns) if 1+a in host.hard_sites]
            C = [j for j,c in enumerate(ns) if 1+2*s+c in host.hard_sites]
            internal.update(host.host_row(mid,i,j) for i in A for j in C)
    assert internal==host.internal=={host.hard_row(0),host.hard_row(1)}
    assert host.rows[0]==(1,2,3) and host.pad_count==613670
    assert host.hard_count-len(internal)+host.pad_count==host.quota
    scores = [(loss(host.rows,w),w) for w in words(6)]
    opt = min(v for v,_ in scores)
    witness = next(w for v,w in scores if v==opt)
    assert opt==1 and 3*host.old_count//32==8018016
    if full:
        sat = [True]*(6*s+1)
        for v in range(1,3*s+1):
            sat[-v] = False
        for i,cloud in enumerate(host.clouds,1):
            for v in cloud:
                sat[v],sat[-v] = bool(witness[i]),not witness[i]
        cost = 0
        for row_count,(a,b,c) in enumerate(host.received(),1):
            cost += not (sat[a] or sat[b] or sat[c])
        assert row_count==host.old_count and cost==opt*host.copies**3
        return row_count,cost
    return host.old_count,opt*host.copies**3


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    print("base scores and coherent clone words",clone_controls())
    print("forest formulas and directly scored affine words",forest_controls())
    print("flat control words and one-defect exact solutions",flat_control())
    print("fixed-host clauses and optimum",fixed_host(args.full),"literal stream",args.full)
