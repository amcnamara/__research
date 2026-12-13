"""Check serial route acquisition, simultaneous pool moves and the measured pair."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random
from sys import argv
from types import SimpleNamespace

import networkx as nx

from branching_on_visible_binary_effects_in_prism_guards import EffectExtension
from check_few_assignments_of_a_binary_prism_component import closure
from check_signed_gate_recovery_for_qhorn_prism_markers import branch_measure
from check_the_guarded_split_twice_at_the_numbered_prism_marker import data
from check_the_one_sixth_guarded_prism_marker import ok
from check_the_two_directed_cycles_of_a_mixed_prism_guard import (
    SignedPaths, narrow, shuffle)
from cliques_on_both_signed_prism_rails_at_six_uses import SixUsePair
from count_the_remaining_pools_of_a_six_use_prism_guard import ActiveFiber
from packed_names_for_both_paths_on_the_six_regular_guard import (
    CheckBundles, actual_program, all_pivots_true, first_code)
from reading_a_single_viable_pair_in_an_unpadded_six_use_prism_guard import (
    CoreOffer, UnpaddedPair, forced, pin_rails, pool_cube)
from signed_gate_recovery_for_qhorn_prism_markers import chart
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def grid(t, odd=True):
    """Unmodified serial printer with column-ordered clauses and row-ordered variables."""
    cells = [j for col in range(t) for j in range(col,t*t,t)]
    if not odd:
        return SixGuard.compile(t*t,[(i+1,-i-1) for i in cells])
    rows = [(a*(3*i+1),b*(3*i+2),c*(3*i+3)) for i in cells
            for a,b,c in ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))]
    return SixGuard.compile(3*t*t,rows)


def control():
    return [SixGuard.compile(1,(c,(-1,))) for c in ((1,-1,1),(1,1,-1))]


def previous(n,rows):
    try:
        EffectExtension(SimpleNamespace(n=n,clauses=rows))
    except ValueError as err:
        assert "no affordable list of binary effects" in str(err)
        return False
    return True


def literal(g,inv,W):
    program = actual_program(g.N,g.clauses,inv)
    rec = data(SimpleNamespace(program=program))
    cost,limit = branch_measure(rec)
    assert cost>limit
    packing = CheckBundles(program)
    n = packing.N
    assert Fraction(524643,134217728)<Fraction(1,128)
    heat = Fraction(1,1<<(g.N+4))
    assert 13*n+217>g.N+4
    rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
    prior = SixUsePair(rec)
    assert prior.bound == 2
    reader = UnpaddedPair(rec)
    assert reader.g.clauses == tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
    assert not previous(g.N,reader.g.clauses)
    offer = reader.offer
    assert offer.bound <= W
    words = [(0,)*g.N,(1,)*g.N]
    ratio = Fraction(W,W+1)
    if W>2:
        assert abs(ratio-prior.coin.probability())-heat>Fraction(1,7)
        assert (abs(ratio-offer.coin.probability())+heat <= offer.coin.error
                < Fraction(1,10000))
        choices = [offer,UnpaddedPair(rec,first_only=True).offer]
        for item in choices:
            names = sorted(item.word)
            assert names == list(range(1,g.N+1))
            cand = [item.word,item.fiber.unrank(item.fiber.mass-1)]
            moved = {x for _,q in item.moves for x in q}
            cand.append({x:v^int(x in moved) for x,v in item.word.items()})
            assert item.bound<=W
            for w in cand:
                row = tuple(w[x] for x in names)
                assert ok(row,g.clauses)
                if row not in words:
                    words.append(row)
    else:
        assert offer.coin is None and offer.parts.fixed is None
    rng = Random(124)
    assert all(offer.floor_coin(rng) in (0,1) for _ in range(12))
    selections = first_code(rec,reader.g,words)
    assert len(set(selections))==len(selections)
    assert Counter(int(rec.marker in w)^inv for w in selections)=={0:1,1:len(words)}
    taps = Counter(packing.verify(w,int(i!=0)) for i,w in enumerate(selections))
    assert taps=={(0,0):1,(0,1):len(words)}
    print("n, inversion, W, pins, limit, taps, count bound",g.N,inv,W,cost,limit,taps,offer.bound,flush=True)


def prints():
    all_pivots_true()
    examples = control()+[SixGuard.compile(1,((1,),(-1,))),grid(1)]
    for g,W in zip(examples,(11234,6806,2,595060390658),strict=True):
        for inv in (False,True):
            literal(g,inv,W)

def minor(g, t):
    """Exhibit a complete bipartite minor after deleting all forced active sites.

    Only the check of the minor uses the generating order. Four ordinary
    active cores witness both values of each needed contact. Each retained
    pool site can move alone on at least one of these four assignments.
    """
    p = SignedPaths(g.clauses)
    m = t*t
    assert g.N == 252*m+15 and len(p.core) == 44*m
    P,Q = p.pools
    assert len(P) == len(Q) == 60*m+2
    columns = [set(P[8*m+2+12*t*j:8*m+2+12*t*(j+1)]) for j in range(t)]
    rows = [set(Q[47*m+2+9*t*i:47*m+2+9*t*(i+1)]) for i in range(t)]
    free = set()
    values = {}
    for triple in ((1,0,0),(0,1,0),(0,0,1),(1,1,1)):
        w = g.encode(triple*m)
        assert ok(w,g.clauses)
        for x,v in enumerate(w,1):
            if values.setdefault(x,v)!=v:
                free.add(x)
        # A site can change iff its initially true literal never stands alone.
        blocked = set()
        for c in g.clauses:
            truth = [abs(x) for x in c if w[abs(x)-1]==(x>0)]
            if len(truth)==1:
                blocked.update(truth)
        free.update(p.names-blocked)
    core = p.core
    rails = pin_rails(p)
    H = nx.Graph()
    for c in g.clauses:
        # Retain also a binary contact if its third literal is a pinned
        # false rail. All other retained clauses have three witness sites.
        if all(abs(x) in free or (abs(x) in rails and rails[abs(x)] != (x>0))
               for x in c):
            H.add_edges_from(combinations([abs(x) for x in c if abs(x) in free],2))
    for k in range(m):
        i,j = divmod(k,t)
        a = g.positions[12*(t*j+i)]+1
        b = g.positions[g.routes.branches[3*k][0]]+1
        assert a in core and b in core
        assert H.has_edge(a,b)
        assert H.has_edge(a,P[8*m+2+12*(t*j+i)])
        assert H.has_edge(b,Q[47*m+2+9*k+1])
        columns[j].add(a)
        rows[i].add(b)
    pieces = rows+columns
    assert sum(map(len,pieces)) == len(set().union(*pieces))
    assert all(s <= free and nx.is_connected(H.subgraph(s)) for s in pieces)
    return sum(map(len,pieces))

def stress():
    for t in (1,2,3,5,8):
        g = grid(t)
        witness = minor(g,t)
        offer = CoreOffer(g.clauses)
        k = sum(len(i) for _,i in offer.moves)
        assert 96*k+53>=g.N
        assert prod(map(len,offer.parts.tables))==48**(t*t)
        assert offer.parts.width==26 and witness==23*t*t
        if t<=3:
            p = offer.p
            residual = closure(g.clauses,pin_rails(p)|forced(p))
            assert not previous(g.N,residual)
            easy = grid(t,False)
            q = SignedPaths(easy.clauses)
            tie = closure(easy.clauses,pin_rails(q)|forced(q))
            chart(easy.N,tie)
            assert previous(easy.N,tie)
        print("minor side, n, branch names, k, bound bits",t,g.N,witness,k,
              offer.bound.bit_length(),flush=True)


def one_trial(g, word, scramble):
    rows,key = shuffle(g.clauses,scramble)
    p = SignedPaths(rows)
    w = {key[j]:v for j,v in enumerate(word,1)}
    result = pool_cube(p,w)
    moved = {x for _,q in result for x in q}
    k = len(moved)
    assert 96*k+53>=g.N
    assert narrow(rows,{x:v^int(x in moved) for x,v in w.items()})==[]
    assigned = {x:w[x] for x in p.core}
    if g.N<400:
        assert ActiveFiber(p,assigned).mass>=4<<k
    return k


def repeats():
    total = 0
    rng = Random(2008)
    for length in (1,2,3):
        for n in (1,3,8,32,128):
            g = SixGuard.compile(1,((1,)*length,)*n)
            w = g.encode((1,))
            k = one_trial(g,w,length*n)
            if n==128:
                site = pool_cube(SignedPaths(g.clauses),dict(enumerate(w,1)))
                print("one variable, width, n, shuffled k, issued k",length,g.N,k,
                      [len(q) for _,q in site],flush=True)
        for n in range(1,5):
            for _ in range(12):
                word = [rng.randrange(2) for _ in range(n)]
                data = []
                for _ in range(n+1):
                    c = [rng.randrange(1,n+1) for _ in range(length)]
                    c = [x*rng.choice((1,-1)) for x in c]
                    if not ok(word,[c]):
                        c[0] = -c[0]
                    data.append(tuple(c))
                g = SixGuard.compile(n,data)
                one_trial(g,g.encode(word),n*1000+total)
                total += 1
    print("renumbered mixed rows, words",total,flush=True)


class PassThrough:
    def __init__(self, ranks):
        self.ranks = iter(ranks)

    def randrange(self,n):
        size,choice = next(self.ranks)
        assert n==size and 0<=choice<n
        return choice


def exact_controls():
    guards = control()+[SixGuard.compile(1,((1,),(-1,))),grid(1)]
    for g,W in zip(guards,(11234,6806,2,595060390658),strict=True):
        r = CoreOffer(g.clauses)
        p = r.p
        if g.N==107:
            pairs = [(a,b) for a,b in product(p.paths(0),p.paths(1))
                     if not set(a).intersection(b)]
            assert len(pairs)==1
        weights = [ActiveFiber(p,w).mass for w in r.parts.assignments()]
        assert 2+sum(weights)==W and all(q>0 for q in weights)
        assert r.floor_coin(PassThrough([(3,1)]))==1
        T = 3
        miss = Fraction(1,3)
        tape = [(3,0)]
        for a in weights:
            assert r.floor_coin(PassThrough(tape+[(T+a,a-1)]))==1
            tape.append((T+a,a))
            miss *= Fraction(T,T+a)
            T += a
            assert miss==Fraction(1,T)
        assert miss==Fraction(1,W+1)
        assert r.floor_coin(PassThrough(tape))==0
        short = CoreOffer(shuffle(g.clauses,21)[0])
        assert W==2+sum(ActiveFiber(short.p,w).mass for w in short.parts.assignments())
        print("n, W, core words, min, max, forced visits",g.N,W,len(weights),
              min(weights,default=0),max(weights,default=0),len(tape),flush=True)

if __name__=="__main__":
    if not argv[1:] or "--count" in argv:
        stress()
        repeats()
        exact_controls()
    if not argv[1:] or "--prints" in argv:
        prints()
