"""Exact mass checks, bad anchor tapes and small literal regressions for rare signs."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_centroid_factors_of_refactored_sat_joins import Print, legal, matrix
from compressing_restored_observations_on_a_signed_product_fiber import RestoredObservations
from rare_restored_sat_parities_by_conditional_tree_completions import (
    Choice, ConditionalParity, Counts, ParityCover, Tree)
from semilinear_shift_grouping import bits


def pair_of_rings(n, scrambled=False):
    names = list(range(1,4*n+3))
    p = Print(names)
    p.begin()
    rng = Random(439)
    wires = names
    if scrambled:
        wires = [p.value([names[i] for i in bits(mask)]) for mask in matrix(len(names),rng)]
    probes = []
    for j in range(2):
        part = wires[2*n*j:2*n*(j+1)]
        for i in range(n):
            p.parity([p.mul(part[2*i],part[2*i+1]),part[2*(i-1)]])
        probes.append(p.mul(part[0],wires[-2+j]))
    rng.shuffle(p.blocks[0])
    rng.shuffle(names)
    return RestoredObservations(names,p.blocks),p.blocks[0],probes


def check_table(c):
    # Tabulate all valid paths, then check every cylinder by direct filtering.
    all_paths = {}
    zlabels = c.labels
    for j in range(c.base.total):
        z,path = c.base.root_at(j,zlabels)
        key = tuple(path[i] for i in range(len(path)))
        assert key not in all_paths
        all_paths[key] = z
    mass = Counter()
    for pins,n in c.terms:
        expected = {p for p in all_paths if all(p[i]==t for i,t in pins)}
        assert n==len(expected)
        alt = Counts(c.tree,pins)
        seen = set()
        for j in range(n):
            z,path = alt.root_at(j,zlabels)
            key = tuple(path[i] for i in range(len(path)))
            assert all_paths[key]==z
            mass[key] += 1
            seen.add(key)
        assert expected==seen
    assert sum(mass.values())==c.weight
    correct = {}
    for path,z in all_paths.items():
        m = mass[path]
        assert m==c.overlap(path)
        assert m%2==c.test(z)
        if m%2:
            correct[path] = Fraction(m,c.weight)*Fraction(1,m)
    if correct:
        assert set(correct.values())=={Fraction(1,c.weight)}
        assert sum(correct.values())==Fraction(len(correct),c.weight)
    else:
        assert not c.terms
    return Counter(mass.values())


class NextDigit(Exception):
    pass


class Tape:
    def __init__(self,digits):
        self.digits = iter(digits)

    def randrange(self,n):
        if n==1:
            return 0
        k = next(self.digits,None)
        if k is None:
            raise NextDigit(n)
        assert k<n
        return k


def exact_tapes():
    tree = Tree(((1,),()),
                ((Choice(0,(0,),0),Choice(0,(0,),1)),
                 (Choice(0,(),0),Choice(0,(),2))),0)
    seen = Counter()
    overlap = Counter()

    def visit(digits,prob):
        try:
            c = ParityCover(tree,lambda z:z==3,2,Tape(digits))
        except NextDigit as exc:
            n, = exc.args
            for k in range(n):
                visit(digits+[k],prob/n)
            return
        seen[c.weight] += prob
        overlap.update(check_table(c))
    visit([],Fraction(1))
    assert sum(seen.values())==1
    assert sum(n*p for n,p in seen.items())==Fraction(9,2)
    assert overlap[2] and overlap[3]
    estimate = ParityCover(tree,lambda z:z==3,2,Random(68)).estimate(4,8)
    assert abs(estimate-1)<=Fraction(1,4)
    print("single accepted atom",dict(sorted(seen.items())),dict(overlap))


def bad_tape(r):
    # The rare root transition forces a unique suffix. The other permits all 2^r.
    tree = Tree((tuple(range(1,r+1)),)+((),)*r,
                ((Choice(0,(0,)*r,0),Choice(0,(1,)*r,1)),)+
                ((Choice(0,(),0),Choice(0,(),0),Choice(1,(),0)),)*r,0)
    common = ParityCover(tree,bool,1,Tape([0]+[0]*r))
    rare = ParityCover(tree,bool,1,Tape([2**r]+[0]*r))
    assert common.weight==1 and rare.weight==2**(r+1)+1
    assert Fraction((2**r)*common.weight+rare.weight,2**r+1)<3
    print("hostile fixed tape",r,common.weight,rare.weight)


def sibling_tests():
    # Conditional states, collisions of visible labels, unreachable transitions.
    rng = Random(6200)
    shapes = ((1,2),(3,),(),())
    trials = 0
    overlap = Counter()
    for _ in range(10):
        menus = tuple(tuple(Choice(s,t,rng.randrange(32)) for s in range(2)
                            for t in product(range(2),repeat=len(row)) for _ in range(2))
                      for row in shapes)
        tree = Tree(shapes,menus,1)
        for degree in range(5):
            masks = [i for i in range(32) if i.bit_count()<=degree and rng.getrandbits(1)]
            def test(z):
                return sum(z&m==m for m in masks)%2
            c = ParityCover(tree,test,degree,rng)
            overlap.update(check_table(c))
            trials += c.base.total
    assert max(overlap)>=3
    print("sibling derivations",trials,"maximum overlap",max(overlap))


def pack(w):
    return sum(b<<i for i,b in w.items())


def compare_words(read,rows,c):
    old = {pack(read.join.unrank(i)) for i in range(read.join.count())}
    new = set()
    h = Counter()
    for i in range(c.base.total):
        z,path = c.base.root_at(i,c.labels)
        w = read.entry(z)
        assert set(w)==read.labels and legal(rows,w)
        new.add(pack(w))
        h[c.overlap(path)%2] += 1
    assert old==new and len(new)==c.base.total
    return h[1]


def cycle_test(n,scramble):
    read,rows,probes = pair_of_rings(n,scramble)
    c = ConditionalParity(read,probes,1,Random(818))
    total = 4*(2**n+1)**2
    accepted = 2*(2**(n+1)+1)
    assert c.cover.base.total==total
    assert read.join.network.width==2
    if n<=4:
        assert compare_words(read,rows,c.cover)==accepted
        check_table(c.cover)
        assert ConditionalParity(read,probes*2,1,Random(4)).draw() is None
        alt = ConditionalParity(read,probes,0,Random(5))
        check_table(alt.cover)
        assert alt.draw()[0] and alt.cover.weight>=total-accepted
    trials = []
    for _ in range(16):
        w,t = c.draw()
        assert set(w)==read.labels and legal(rows,w)
        assert w[probes[0]]!=w[probes[1]]
        trials.append(t)
    print("two rings",n,scramble,len(rows),accepted,total,c.cover.weight,
          len(c.cover.terms),c.cover.calls,trials[0],sum(trials))


def hard_count():
    for n in (2,3):
        edges = tuple(combinations(range(1,n+1),2))
        read,rows,p = graph_control(n,edges,1)
        assert read.join.network.width==0
        c = ConditionalParity(read,p,1,Random(13))
        t = compare_words(read,rows,c.cover)
        total = (2**n)*9**len(edges)
        assert c.cover.base.total==total
        assert total-2*t==sum(9**sum(x[i-1]*x[j-1] for i,j in edges)
                              for x in product(range(2),repeat=n))
        assert (total-2*t)%9==n+1
        w,_ = c.draw()
        assert legal(rows,w) and sum(w[v] for v in p)%2
        print("clique control",n,len(rows),t,total,(total-2*t)%9)


def graph_control(n,edges,k):
    names = list(range(1,n+1))
    p = Print(names)
    p.begin()
    probes = []
    for i,j in edges:
        for _ in range(2*k):
            y,z = p.site(),p.site()
            names.extend((y,z))
            p.gate((y,z),lambda a,b:not (a and b))
            probes.extend((p.mul(-i,y),p.mul(-j,z)))
    return RestoredObservations(names,p.blocks),p.blocks[0],probes


def signed_limits():
    from check_restored_observations_on_the_signed_product_fiber import chain
    lab,bl,live,forced,_,probe,_ = chain(3,cycle=True,add_free=True)
    r = RestoredObservations(lab,bl,degree=2)
    assert r.join.count()==108
    for labels in ([probe],live,forced):
        c = ConditionalParity(r,labels,1,Random(88))
        check_table(c.cover)
        count = compare_words(r,bl[0],c.cover)
        if labels==forced:
            assert count==0 and c.draw() is None and c.cover.estimate(2,4)==0
        else:
            assert count and legal(bl[0],c.draw()[0])
        print("restored",c.cover.k,len(bl[0]),count,c.cover.weight)
    for case in range(3):
        p = Print([1,2,3])
        p.begin()
        p.parity([1,2])
        p.parity([3,1])
        q = p.mul(1,3)
        if case:
            p.parity([2],1)
        if case==2:
            p.parity([1],0)
        r = RestoredObservations([1,2,3],p.blocks)
        assert r.join.network is None and r.join.count()==2-case
        c = ConditionalParity(r,[q],1,Random(3))
        if case<2:
            assert c.draw()[0][q]==1 and compare_words(r,p.blocks[0],c.cover)==1
        else:
            assert c.draw() is None


if __name__ == "__main__":
    exact_tapes()
    bad_tape(60)
    sibling_tests()
    hard_count()
    signed_limits()
    for n in (2,4,8,16):
        cycle_test(n,n<=4)
