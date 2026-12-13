"""Check all local assignments independently, then the full three-address integer join."""
from collections import Counter
from random import Random

from permuted_singletons_on_cycles_of_paired_prism_contacts import (
    CycleContacts,ReceivedCycles,compact,bitset)
from shared_color_completions_at_the_prism_marker import SharedColorTable


def check(h,want,full):
    direct = list(h.direct())
    assert len(direct)==len(set(direct)) and set(direct)==want
    n = h.n
    issued = {}
    for chosen in direct:
        labels = h.selection(chosen)
        issued[frozenset(labels)] = chosen
    assert len(issued)==len(direct)
    # Keep the actual labels distinguishable despite the address relabelling.
    order = list(range(len(h.triples)))
    Random(405+n).shuffle(order)
    received = [tuple((x+5)*13 for x in h.triples[e]) for e in order]
    for index in (0,1,2,9*n,9*n+1,9*n+2):
        mark = order.index(index)
        g = ReceivedCycles(received,mark)
        good = Counter()
        for m in g.candidates():
            vals = g.weight(m)
            if sum(vals):
                assert sum(vals)==1
                labels = frozenset(order[j] for j in g.selected(m))
                assert labels in issued
                good[labels] += 1
            else:
                try:
                    g.selected(m)
                except ValueError:
                    continue
                raise AssertionError("zero mass was accepted")
        assert set(good)==set(issued) and set(good.values())=={1}
        b = sum(index in labels for labels in issued)
        assert g.counts()==(len(issued)-b,b)
        if full and index in (0,1):
            jt = SharedColorTable(received,mark)
            cells = [jt.table(sorted(j for o in rows for j in o.labels)) for rows in g.cells]
            # Greedy minimum boundary. Always merge two adjacent components.
            while len(cells)>1:
                k,a,b = min(((x.boundary^y.boundary).bit_count(),i,j)
                            for i,x in enumerate(cells) for j,y in enumerate(cells)
                            if i<j and x.boundary&y.boundary)
                r = jt.merge(cells.pop(b),cells.pop(a))
                assert r.boundary.bit_count()==k
                cells.append(r)
            root, = cells
            assert root.total()==g.counts()
            assert {frozenset(order[j] for j in jt.unrank(root,b,i))
                    for b,lim in enumerate(root.total()) for i in range(lim)}==set(issued)


def rotation():
    for n in range(3,10):
        h = CycleContacts.shift(n)
        want = {frozenset()}
        if n%2==0:
            want.update(frozenset(range(j,n,2)) for j in range(2))
        check(h,want,n<=6)
        print("shift",n,"direct",len(want))
    both = [compact(True),compact(False)]
    assert sum(x!=y for x,y in zip(both[0].triples,both[1].triples))==4
    for inverted in (True,False):
        a,b = [h.program(inverted).program for h in both]
        assert a.default==b.default and sum(x!=y for x,y in zip(a.successor,b.successor))==8
    for i,h in enumerate(both):
        options = [frozenset()]
        if not i:
            options.extend((frozenset((2,3)),frozenset((2,4))))
        check(h,set(options),True)
        for inverted in (False,True):
            f = h.program(inverted)
            hist = Counter()
            for m in options:
                x = bitset(h.selection(m))
                w = f.lift(x)
                assert f.decode(w)==x and (w==f.program.default)==(not m)
                b = ((w>>(f.program.marker-1))&1)^inverted
                assert b==bool(m)
                hist[b]+=1
            assert hist[0]==1 and hist[1]==2*(1-i)
            print("triangles",h.sigma,"inverted",inverted,hist[0],hist[1])


if __name__=="__main__":
    rotation()
