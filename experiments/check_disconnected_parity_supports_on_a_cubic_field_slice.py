"""The actual free-label restrictions on a slice, without allocating the full graph."""
from itertools import combinations
from random import Random
from functools import reduce
from operator import xor

from check_tree_width_after_pinning_the_shuffled_cubic_syndrome import (
    dummy_basis,exponents,rank)
from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import infer,path,Refusal
from orienting_disconnected_cubic_checks_by_transitive_comparison import propagate


P = (3,11,12,17,32,53)
Q = (2,4,8,12,13,15)
D = (2,3,4,20,21,22,23)
SINGLE = (8,11,13,15,17,32,53)


def expression(xs):
    return reduce(xor,xs,0)


def bitset(xs):
    return expression(1<<i for i in xs)


def lift(row,free,rng):
    # Include the requested entries and optional J entries.
    space = {}
    for x in free:
        a,b = x,1<<x
        while a and a.bit_length() in space:
            v,w = space[a.bit_length()]
            a,b = a^v,b^w
        if a:
            space[a.bit_length()] = a,b
        elif rng.randrange(2):
            row ^= b
    extra = expression(i for i in range(row.bit_length()) if row>>i&1)
    while extra:
        v,w = space[extra.bit_length()]
        extra,row = extra^v,row^w
    return row


def rows(g,rng):
    n = 64*g
    all_sites = set(range(n))
    rest = sorted(all_sites-{64*i+z for i in range(g) for z in (*D,*SINGLE,12)})
    # The field forms 0..n-1 are all binary combinations of their low bits.
    # The parity rows supported on the slice are exactly XOR-zero sets.
    js = []
    pivots = {}
    while len(js)<len(rest)-(n-1).bit_length():
        h = lift(0,rest,rng)
        if h.bit_count()<6:
            continue
        y = h
        while y and y.bit_length() in pivots:
            y ^= pivots[y.bit_length()]
        if y:
            pivots[y.bit_length()] = y
            js.append(h)
    more = []
    tips = []
    for i in range(g):
        shift = 64*i
        for s in [*zip(D,D[1:]),*((11,13) if a==11 else (a,) for a in SINGLE)]:
            add = {shift+a for a in s}
            must = set(rest[:4]+rest[-4:])|({x+d for x in add for d in (-1,1)} & set(rest))
            more.append(lift(bitset(add|must),sorted(set(rest)-must),rng))
        tips.extend([bitset(P)<<shift,bitset(Q)<<shift])
    h = js+more+tips
    assert len(h)==rank(h)==n-(n-1).bit_length()
    raw = [[i for i in range(n) if y>>i&1] for y in h]
    assert all(len(p)>=4 and not expression(p) for p in raw)
    return raw


def strict(a,b):
    ls = {x:i for i,t in enumerate(a) for x in t}
    rs = {x:i for i,t in enumerate(b) for x in t}
    return any((ls[x]-ls[y])*(rs[x]-rs[y]) for x,y in combinations(ls.keys()&rs.keys(),2))


def active_slice():
    old,u = 63366,64
    powers = exponents(22)
    anchors = [dummy_basis(powers,i,old,u)[i-1] for i in (1,2)]
    vectors = dummy_basis(powers,3,old,u)
    # On both fixed coordinates equal to 1 each point of the following slice is linear-affine.
    assert rank(anchors+vectors[:10])==12
    for g in (1,2,4,8,16):
        n = 64*g
        rng = Random(7811+g)
        raw = rows(g,rng)
        names = list(range(n))
        rng.shuffle(names)
        trials = [path([names[x] for x in p])[::rng.choice((-1,1))] for p in raw]
        main = trials[:-2*g]
        tips = trials[-2*g:]
        main_sites = {x for a in main for t in a for x in t}
        assert len(main_sites)==n-g and len(infer(main,main_sites))==8
        assert all(not strict(a,b) for a in tips for b in trials if a is not b)
        rng.shuffle(trials)
        assert failure(infer,trials,set(names))
        stats = {}
        choices = propagate(trials,set(names),stats)
        assert len(choices)==8 and tuple(names) in choices
        print("slice, checks, strict components, batches, orders",
              n,len(raw),1+2*g,stats["batches"],len(choices))
    tied = [path(range(12)),path(range(10,20))]
    assert failure(infer,tied,set(range(20))) and failure(propagate,tied,set(range(20)))
    print("a tied pair alone does not propagate")


def failure(method,paths,names):
    try:
        method(paths,names)
    except Refusal:
        return True
    return False


if __name__=="__main__":
    active_slice()
