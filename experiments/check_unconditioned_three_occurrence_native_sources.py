"""No-evidence native transfers, minimum signed trees, switched Hall words and cubic phases."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random
from types import SimpleNamespace

from check_native_sampling_after_summing_private_leaves import full_atom, words
from check_sat_loss_at_five_row_junctions import print_native
from counting_cubic_fano_port_words import PortDeletion
from recovering_signed_five_row_paths import recover_printed_junctions
from unconditioned_three_occurrence_native_sources import (
    BITS, COLD, IntervalCore, PendantNetwork, cheapest_trees, effective,
    hall_perfect_word, pendant_rows, printed_word, thermal_table, truth_odds_factor, uniqueness_sign,
)


def polynomial_product(*linear):
    coeff = [F(1)]
    for a,b in linear:
        coeff = [a*x+b*y for x,y in zip(coeff+[0],[0]+coeff)]
    return coeff


def polynomial_controls(h):
    a,b,c = [h[i:i+2] for i in range(3)]
    terms = [(3,(a,a,c,c)),(4,(a,a,b,c)),(6,(a,b,b,c)),(4,(a,b,c,c)),(-1,(b,b,b,b))]
    coeff = [sum(k*p for (k,_),p in zip(terms,col))
             for col in zip(*(polynomial_product(*xs) for _,xs in terms))]
    assert coeff[0] < 0 and all(x>0 for x in coeff[1:])
    for u in (0,F(1,20),F(5,17),1,2):
        assert uniqueness_sign(effective(h,u)) == sum(c*u**i for i,c in enumerate(coeff))
    h0,h1,h2,h3 = h
    assert h0 < h1 < h2 < h3 and h0*h2 < h1*h1 and h1*h3 <= h2*h2 and h0*h3 < h1*h2
    assert h1*(h0*h3+h1*h2) > 2*h0*h2*h2
    assert 2*h1*h1*h3 > h2*(h0*h3+h1*h2)


@cache
def signed_trees(size):
    if not size:
        return ((),)
    def arm(n):
        return ((s,x,y) for i in range(n) for x in signed_trees(i) for y in signed_trees(n-1-i)
                for s in BITS)
    found = {(a,) for a in arm(size)}
    for i in range(1,size):
        for left in arm(i):
            for right in arm(size-i):
                found.add((left,right))
    return tuple(sorted(found))


def exact_minimum(decorated, stop):
    h = thermal_table(decorated,COLD)
    polynomial_controls(h)
    odds,trees = cheapest_trees(h,stop)
    assert all(a>b for a,b in zip(odds,odds[1:]))
    threshold = 23536900903 if decorated else 23999438618
    assert uniqueness_sign(effective(h,F(threshold,10**12))) < 0
    assert uniqueness_sign(effective(h,F(threshold+1,10**12))) > 0
    assert all(uniqueness_sign(effective(h,u))>0 for u in odds[:-1])
    assert uniqueness_sign(effective(h,odds[-1]))<0
    uniform_cap = 7 if decorated else 8
    cross = lambda u:(h[0]+u*h[1])*(h[2]+u*h[3])/(h[1]+u*h[2])**2
    assert cross(odds[uniform_cap+1]) < F(1,9) < cross(odds[uniform_cap])
    @cache
    def evaluate(tree):
        total = F(1)
        for sign,left,right in tree:
            z = truth_odds_factor(h,evaluate(left),evaluate(right))
            total *= z if sign else 1/z
        return total
    checked = 0
    for n in range(5):
        candidates = signed_trees(n)
        assert min(map(evaluate,candidates)) == odds[n]
        checked += len(candidates)
    full, history = F(1), []
    for depth in range(4):
        bond = effective(h,full)
        history.append(uniqueness_sign(bond)>0)
        if depth<3:
            full=truth_odds_factor(h,full,full)**2
    assert history == [True,True,True,False]
    def signed_depth_and_odds(shape, table):
        sub = [[signed_depth_and_odds(child, table) for child in arm] for arm in shape]
        depth = 1+max((value[0] for arm in sub for value in arm),default=-1)
        u = prod((truth_odds_factor(table, *(value[1] for value in arm)) for arm in sub),start=F(1))
        return depth,u
    for target in BITS:
        table = thermal_table(target,COLD)
        depth, u = signed_depth_and_odds(trees[-1],table)
        assert depth == 3 and (uniqueness_sign(effective(table,u))<0) == (stop==17 or target)
    return trees[-1], odds[-1], checked


def transformed(rows, rng):
    sites = sorted({abs(a) for row in rows for a in row})
    names = sites.copy()
    rng.shuffle(names)
    signs = {u:(-1 if rng.randrange(2) else 1)*v for u,v in zip(sites,names)}
    result = []
    for row in rows:
        changed = [signs[abs(a)]*(1 if a>0 else -1) for a in row]
        rng.shuffle(changed)
        result.append(tuple(changed))
    rng.shuffle(result)
    return tuple(result),signs


def literal_score(rows, word):
    return sum(all(word[abs(a)]==(a<0) for a in row) for row in rows)


def hall_controls(rng):
    native = 0
    for n in (3,4,5,7,9,13):
        for _ in range(8):
            rows = tuple(tuple((1+(i+j)%n)*rng.choice((-1,1)) for j in (0,1,2)) for i in range(n))
            for decorated in BITS:
                word = hall_perfect_word(rows,decorated)
                _,_,blocks = print_native(rows,decorated)
                assert literal_score(rows,word) == 0
                for block in blocks:
                    assert literal_score(block,word)==0
                    native += len(block)
    # Large named IDs should not allocate an integer with exponentially many bits.
    sparse = ((2**70,-2**82,2**93),)
    word = hall_perfect_word(sparse,True)
    _,_,blocks = print_native(sparse,True)
    assert len(word)==17 and literal_score(blocks[0],word)==0
    return native+len(blocks[0])


def microscopic_atom(law, word):
    encoded = {v:word[v]^switch for v,switch in law.flip.items()}
    core = {v:encoded[v] for v in law.ports}
    mass = law.weight(core)
    for u,v,root,(a,b),bond in law.core_edges:
        j = (core[u]^a)+(core[v]^b)
        b = encoded[root]
        mass *= law.h[j+b]*law.message[root][b]/bond[j]
    for v in law.order:
        for arm in law.children[v]:
            _,a,b = arm
            weights = law.arm_weights(arm,encoded[v])
            mass *= weights[2*encoded[a]+encoded[b]]/sum(weights)
    raw = {v:word[v] for v in law.flip}
    raw_mass = (1 << (len(law.clauses)+1))*prod(
        law.h[sum(raw[abs(a)]^(a<0) for a in row)] for row in law.clauses)
    assert mass == raw_mass
    fixed = SimpleNamespace(pins=raw,ports=(),weight=lambda _:mass,
                            clauses=law.clauses,edges=law.clauses,t=law.t,decorated=law.decorated)
    full_atom(fixed,word)


def named_networks(decorated, tree, min_odds, rng):
    edges = tuple(combinations(range(1,5),2))
    matching = ((1,2),(3,4))
    checks = scores = restored = 0
    for shape,expected in (((),F(1)),((((),()),),outgoing_one(decorated)),(tree,min_odds)):
        rows = pendant_rows(edges,matching,shape)
        random_rows,switches = transformed(rows,rng)
        law = PendantNetwork(random_rows,decorated)
        assert law.matched
        assert all(law.message[root][1]/law.message[root][0] == expected
                   for _,_,root,_,_ in law.core_edges)
        assert sorted(law.ports)==sorted(abs(switches[v]) for v in range(1,5))
        bond = effective(law.h,expected)
        scale = (1 << (len(rows)+1))*prod(law.message[root][0] for _,_,root,_,_ in law.core_edges)
        for x in words(law.ports):
            y = {v:x[abs(switches[v])] for v in range(1,5)}
            exact = scale * prod(bond[(y[u]+y[v]) if (u,v) in matching else 2-y[u]-y[v]]
                                 for u,v in edges)
            assert law.weight(x) == exact
            checks += 1
        # Every core, including the wrong cut, has a perfect ordinary extension.
        for x in words(law.ports):
            canon = {v:x.get(v,1) for v in law.flip}
            raw = {v:b^law.flip[v] for v,b in canon.items()}
            assert literal_score(random_rows,raw)==0
            scores += len(rows)
        physical = hall_perfect_word(random_rows,decorated)
        _,_,blocks = print_native(random_rows,decorated)
        assert all(literal_score(block,physical)==0 for block in blocks)
        scores += sum(map(len,blocks))
        microscopic_atom(law,law.sample(rng))
        restored += 1
    return checks,scores,restored


def outgoing_one(decorated):
    return truth_odds_factor(thermal_table(decorated,COLD),F(1),F(1))


def printed_controls(decorated,rng):
    edges=tuple(combinations(range(1,5),2))
    example=pendant_rows(edges,((1,2),(3,4)),(((),()),))
    sizes=compared=0
    for original in (((-1,2,3),), ((1,2,3),(-1,4,-5)),
                     ((-1,2,3),(-4,5,-6)), example):
        _,_,blocks=print_native(original,decorated)
        literal=tuple(row for block in blocks for row in block)
        shuffled,rename=transformed(literal,rng)
        recovered,typ,mapping=recover_printed_junctions(shuffled)
        assert typ==decorated and len(recovered)==len(original)
        witness=printed_word(shuffled)
        assert set(witness)==set(map(abs,rename.values())) and literal_score(shuffled,witness)==0
        _,_,returned=print_native(recovered,typ)
        other=tuple(row for block in returned for row in block)
        for _ in range(6):
            x={v:rng.randrange(2) for v in mapping}
            y={abs(w):x[v]^(w<0) for v,w in mapping.items()}
            assert literal_score(other,x)==literal_score(shuffled,y)
            compared+=1
        if original==example:
            draw=printed_word(shuffled,sample=True,rng=rng)
            plain={v:draw[abs(w)]^(w<0) for v,w in rename.items()}
            microscopic_atom(PendantNetwork(original,decorated),plain)
        sizes+=len(literal)
    return sizes,compared


def nonuniform_and_bruteforce(decorated,rng):
    core = [(1,2,5),(1,-3,6),(-1,-4,7),(-2,-3,8),(-2,-4,9),(3,4,10)]
    rows = tuple(core+[(-5,11,12),(6,-13,14)])
    switched,_ = transformed(rows,rng)
    t = F(3,8)
    law = PendantNetwork(switched,decorated,t)
    assert not law.matched
    extra = tuple(v for v in law.flip if v not in law.ports)
    total = F(0)
    # Aggregate histograms of clause truth counts before taking large rational powers.
    weights = {}
    for x in words(law.ports):
        hist = Counter()
        for rest in words(extra):
            encoded = x | rest
            key = [0]*4
            for row in switched:
                key[sum(encoded[abs(a)]^law.flip[abs(a)]^(a<0) for a in row)] += 1
            hist[tuple(key)] += 1
        literal = (1 << (len(rows)+1))*sum(n*prod(a**j for a,j in zip(law.h,key))
                                           for key,n in hist.items())
        assert law.weight(x)==literal
        weights[tuple(x[v] for v in law.ports)] = literal
        total += literal
    sampler = IntervalCore(law)
    comparisons = 0
    for bits in weights:
        fields = dict(sampler.initial)
        for i,v in enumerate(law.ports):
            sides = [sum(m for b,m in weights.items() if b[:i+1]==bits[:i]+(a,)) for a in BITS]
            exact = sides[1]/sides[0]
            for depth in range(len(fields)+1):
                lo,hi = sampler.bounds(v,fields,depth)
                assert lo<=exact<=hi
                comparisons += 1
            assert lo==hi
            PortDeletion.pin(sampler,v,bits[i],fields)
    estimate=law.relative_partition(F(1,5))
    assert F(4,5) <= estimate/total <= F(6,5)
    microscopic_atom(law,law.sample(rng))
    return 2**len(law.flip),comparisons


def hexagonal(side):
    even = lambda x,y:1+2*((x%side)*side+(y%side))
    matching = tuple((even(x,y),even(x,y)+1) for x,y in product(range(side),repeat=2))
    others = [(even(x,y),even(x+dx,y+dy)+1) for x,y in product(range(side),repeat=2)
              for dx,dy in ((-1,0),(0,-1))]
    return list(matching)+others,matching


def homogeneous_count(decorated, rng):
    stop = 12 if decorated else 16
    h = thermal_table(decorated,COLD)
    odds, trees = cheapest_trees(h,stop)
    edges = tuple(combinations(range(1,5),2))
    rows = pendant_rows(edges,((1,2),(3,4)),trees[-1])
    law = PendantNetwork(rows,decorated)
    exact = sum(law.weight(x) for x in words(law.ports))
    estimate = law.relative_partition(F(1,5))
    assert F(4,5) <= estimate/exact <= F(6,5)
    # A real interval stops strictly before exact depth on a larger, weakly interacting core.
    edges,matches = hexagonal(3)
    weak = PendantNetwork(pendant_rows(edges,matches,()),decorated)
    engine = IntervalCore(weak)
    lo,hi=engine.bounds(weak.ports[0],engine.initial,5)
    assert lo < hi < lo*(1+F(1,8*len(weak.ports)))
    sample = weak.sample(rng)
    microscopic_atom(weak,sample)
    return stop,len(law.clauses),len(sample)


def growing_control(decorated,tree,rng):
    edges,matching=hexagonal(6)
    rows,_=transformed(pendant_rows(edges,matching,tree),rng)
    law=PendantNetwork(rows,decorated)
    assert len(law.ports)==72
    _,_,blocks=print_native(rows,decorated)
    shuffled,_=transformed([r for block in blocks for r in block],rng)
    word=printed_word(shuffled)
    assert literal_score(shuffled,word)==0
    return len(rows),len(shuffled),len(word)


def cycle_polynomial_controls():
    checks=0
    for v,c,x in product((F(1,32),F(1,7),F(1,2)),(F(1,3),F(1),F(4)),(F(1,8),F(2,3),F(2),F(9))):
        g=c/v
        A = (1+g*v*v)**2
        B = 2*g*g*v**3 + g*v*v + 4*g*v + 2 - g
        C = (1+g*v)**2
        Q = A*x*x+B*x+C
        # Unreduced difference of the second iterate and identity, divided by the first.
        n,d = g*(1+v*x)**2,(1+x)**2
        second = g*(d+v*n)**2-x*(d+n)**2
        assert second == (n-x*d)*Q
        criterion = (3+4*c)*v*v+(6+4/c)*v-1
        assert B*B-4*A*C == -g*g*(1-v)**2*criterion
        checks+=1
    return checks


if __name__=='__main__':
    rng=Random(279134)
    print("general Hall printed rows",hall_controls(rng),"two-cycle identities",cycle_polynomial_controls(),flush=True)
    for d,stop in ((False,17),(True,13)):
        tree,u,checked=exact_minimum(d,stop)
        print("decorated",d,"minimum tree size, root odds, signed trees",stop,float(u),checked,flush=True)
        print("literal source words and exact interval tests",nonuniform_and_bruteforce(d,rng),flush=True)
        print("shuffled native rows and random energy comparisons",printed_controls(d,rng),flush=True)
        print("switched masses, original row scores, full atoms",named_networks(d,tree,u,rng),flush=True)
        print("unique model tree size, source rows and weak full bits",homogeneous_count(d,rng),flush=True)
        print("hexagonal core ordinary rows, native rows, full witness bits",growing_control(d,tree,rng),flush=True)
