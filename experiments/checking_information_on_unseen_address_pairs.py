"""The two private coordinates of a missed edge have opposite truth.
Check all bounded responses by checking every indicator of the completed row.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from choosing_the_second_translated_failure_list_on_tied_anchors import sign, parity


def parity_bank(x,n):
    """n missing pairs, original parity coefficient x on the 2n positions."""
    size = 1<<(2*n)
    mask = sum(1<<(2*i+x) for i in range(n))
    means = []
    for h in range(4):
        hits = 0
        for rows in product(range(size),repeat=h):
            span = {0}
            for row in rows:
                span |= {v^row for v in span}
            grouped = Counter()
            for u in range(size):
                grouped[tuple(parity(u&a) for a in rows)] += sign(mask&u)
            value = sum(map(abs,grouped.values()))
            assert value==size*(mask in span)
            hits += mask in span
        means.append(F(hits,size**h))
    return means


def simulate(x,n):
    size = 1<<(2*n)
    even = sum(1<<(2*j) for j in range(n))
    masks = (even,2*even)
    target = masks[x]
    true = {u:F(sign(u&target),size) for u in range(size)}
    aligned = Counter()
    direct = Counter()
    guessed = Counter()
    for u in range(size):
        for read in masks:
            # Either read one type at every private pair, or only its parity.
            for kind,ans in (('all',direct),('parity',guessed)):
                if kind=='all':
                    legal = [v for v in range(size) if not ((u^v)&read)]
                else:
                    legal = [v for v in range(size) if not parity((u^v)&read)]
                for v in legal:
                    ans[v] += true[u]/(2*len(legal))
        both = [v for v in range(size) if not any(parity((u^v)&m) for m in masks)]
        for v in both:
            aligned[v] += true[u]/len(both)
    assert aligned==true
    assert direct==guessed=={u:a/2 for u,a in true.items()}


def prior(x):
    # Four anchors, two lists. The first translation is fixed at zero
    # by symmetry, the second colors vertices with up to two colors.
    # Grant the anchor values. Expose a dense independent row before
    # selecting the two translations. No use of any hidden row value.
    edges = list(combinations(range(4),2))
    def unseen(first,second):
        data = 0
        for j,(a,b) in enumerate(edges):
            if (first>>a^first>>b)&1 and not (second>>a^second>>b)&1:
                data |= 3<<(2*j)
        return data
    menus = [[unseen(w,t) for w in range(16)] for t in range(8)]
    # With t=3 the classes are {0,1} and {2,3}.
    assert Counter(m.bit_count() for m in menus[3])=={0:4,2:8,4:4}
    target = sum(1<<(2*j+x) for j in range(6))
    weighted = Counter()
    for row in range(1<<12):
        reached = [sum(((row^target)&v)==0 for v in menu) for menu in menus]
        weighted['fixed'] += reached[3]
        weighted['choose'] += max(reached)
        weighted['minimum'] += min(reached)
        assert max(reached[1:])==max(reached)
    return {key:F(s,16<<12) for key,s in weighted.items()}


if __name__=='__main__':
    for x in (0,1):
        for n in (1,2,3):
            simulate(x,n)
        a,b = (parity_bank(x,n) for n in (1,2))
        prices = [(1+2*p+q)/4 for p,q in zip(a,b,strict=True)]
        seen = prior(x)
        print(x,'fixed',list(map(str,prices)),'known first',seen)
        assert prices==[F(1,4),F(25,64),F(589,1024),F(11845,16384)]
        assert seen['fixed']==F(25,64)
        assert seen['choose']==F(9121,16384)>seen['fixed']
