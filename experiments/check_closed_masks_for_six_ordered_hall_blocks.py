"""Build all 512 local menus directly. No cross-block selector is assumed."""
from collections import Counter
from functools import cache
from itertools import combinations, product


def cells(report):
    return sum(1 << (3*i+j) for i in range(3) for j in range(3)
               if report >> i & 1 and report >> (3+j) & 1)


ALL = tuple(range(512))
need = {w:cells(w) for w in range(64) if w.bit_count()>=4}
menu = [[w for w in need if need[w] & m == need[w]] for m in ALL]
down = [frozenset(b for b in ALL if m & b == b) for m in ALL]
up = [frozenset(b for b in ALL if m & b == m) for m in ALL]
price = []
for m in ALL:
    # All proper subgraphs losing the current report, including jumps.
    price.append(min((max(1+price[x] for x in down[m] if w not in menu[x])
                      for w in menu[m]),default=0))


@cache
def losses(m,w):
    return frozenset(x for x in down[m] if price[x]+1==price[m] and w not in menu[x])


earlier = [frozenset(y for y in up[x] if price[y]<=price[x]+1) for x in ALL]


@cache
def tests(x,w):
    return {a:{y:up[a]&losses(y,w) for y in earlier[x] if y!=x}
            for a in losses(x,w)}


def offer(x,w,current,prior,destinations):
    for a,options in tests(x,w).items():
        if a in current and all(y not in prior or not bs.isdisjoint(destinations)
                                for y,bs in options.items()):
            return a
    return None


def greatest(g,extras=frozenset(),exact=False):
    """Every earlier y through g must be tested, even one outside current."""
    current = down[g]
    while True:
        destinations = current | extras
        gone = {x for x in current if any(
            offer(x,w,current,down[g],destinations) is None
            for w in menu[x] if not exact or w.bit_count()==4)}
        if not gone:
            return current
        current = current-gone


# Six rectangular bases, each with its three one-edge extensions.
rectangles = {511^(s<<i):tuple((511^(s<<i)) | (1<<(j+i)) for j in js)
              for s,shift,js in ((7,3,(0,1,2)),(73,1,(0,3,6)))
              for i in range(0,3*shift,shift)}
bases = frozenset(rectangles)
aligned = frozenset.union(*(frozenset(t) for t in rectangles.values()))


def root_tests():
    assert Counter(price)==Counter({0:247,1:96,2:81,3:60,4:27,5:1})
    assert Counter(w.bit_count() for M in menu for w in M)=={4:672,5:48,6:1}
    assert all(price[y]<=price[x] for x in ALL for y in down[x])
    assert losses(504,46)=={248,440,472,496}
    assert {a for a,D in tests(504,46).items() if D[505]}=={248,472}
    assert {a for a,D in tests(504,46).items() if D[508]}=={440,496}
    assert losses(508,39)=={504}
    full = frozenset(ALL)
    active = [greatest(g,full) for g in ALL]
    strict = [greatest(g) for g in ALL]
    assert all(g in active[g] for g in ALL)
    assert [g for g in ALL if g not in strict[g]]==[511]
    assert all(greatest(g,full,True)==active[g] and greatest(g,exact=True)==strict[g]
               for g in ALL)
    assert sum(map(len,active))==19605 and sum(map(len,strict))==19433
    assert full-active[511]==bases|aligned
    tally = Counter()
    for g,F in enumerate(active):
        for x in F:
            for w in menu[x]:
                a = offer(x,w,F,down[g],full)
                assert a in losses(x,w) and a in F
                tag = "exact" if w.bit_count()==4 else "surplus"
                tally[tag] += 1
                for y in earlier[x]&down[g]:
                    assert losses(y,w)&up[a]
                    tally[tag+" earlier"] += 1
    assert tally["exact"]==6117 and tally["exact earlier"]==21192
    print("current and all earlier tests",tally)
    # Allow every exceptional destination except two rectangles on one shore.
    for shore in bases_for_side():
        for pair in combinations(shore,2):
            assert 511 not in greatest(511,full-set(pair))
    # Four exceptions could now only be two of each. Five suffice.
    for size in (4,5,6):
        counts = Counter()
        for choose in combinations(bases,size):
            live = greatest(511,frozenset(choose))
            assert (511 in live)==(size>=5)
            counts[len(live)] += 1
        print(size,"extra rectangular destinations",counts)


def bases_for_side():
    return tuple(tuple(511^(s<<(i*step)) for i in range(3)) for s,step in [(7,3),(73,1)])


def closed(F):
    for x in F:
        for w in menu[x]:
            a = offer(x,w,F,F,F)
            assert a in F and a in losses(x,w)
            for y in earlier[x]&F:
                assert losses(y,w)&up[a]&F


def families():
    common = frozenset(ALL)-aligned
    assert (len(bases),len(aligned),len(common))==(6,18,494)
    for r,w in zip([127,191,319],[15,23,39]):
        assert losses(r,w)=={63}
    for (x,y),w in zip(combinations([127,191,319],2),[27,43,51]):
        assert tests(63,w) and all(not opts[x] or not opts[y] for opts in tests(63,w).values())
    for base,triple in rectangles.items():
        assert price[base]==3
        for m in [base,*triple]:
            assert all(price[u]<price[m] for u in down[m]-{m})
        for x in triple:
            assert price[x]==4 and any(losses(x,w)=={base} for w in menu[x])
        for x,y in combinations(triple,2):
            assert any(all(not opts[x] or not opts[y] for opts in tests(base,w).values())
                       for w in menu[base] if w.bit_count()==4)
    # Stronger than one chosen diagonal. Check all independent choices.
    for pick in product(*rectangles.values()):
        closed(common|set(pick))
    groups = [common | {triple[i] for triple in rectangles.values()} for i in range(3)]
    assert frozenset.union(*groups)==frozenset(ALL)
    assert all(len(f)==500 for f in groups)
    print("maximal size",len(groups[0]),"choices tested",3**len(rectangles))
    return groups


def legal(graph,names):
    assert len(names)==19 and names<=set(range(36))
    for u in names & set(range(18)):
        for v in names - set(range(18)):
            i,a=divmod(u,3)
            j,b=divmod(v-18,3)
            if i<j or (i==j and not graph[i]>>(3*a+b)&1):
                return False
    return True


def tag(names):
    i=min(v//3 for v in names if v<18)
    assert i==max((v-18)//3 for v in names if v>=18)
    slots=sorted(v%3 + 3*(v>=18) for v in names if (v%18)//3==i)
    assert len(slots)>=4
    return i,sum(1<<j for j in slots[:4])


def physical(groups):
    # Three corners followed by three companion blocks. Earlier settings
    # can gain their extra price in different coordinates.
    F = next(f for f in groups if 127 in f)
    x = (510,510,510,63,95,95)
    y = (510,510,510,127,95,95)
    z = (510,510,510,63,127,95)
    assert all(m in F for point in (x,y,z) for m in point)
    # Keep five local names and omit one earlier column.
    w = set(range(9,11))|set(range(12,18))|set(range(19,30))
    assert tag(w)==(3,27) and all(legal(t,w) for t in (x,y,z))
    a = min(v for v,D in tests(x[3],27).items() if v in F and
            all(not D[p].isdisjoint(F) for p in (earlier[x[3]]&F)-{x[3]}))
    dest = (*x[:3],a,*x[4:])
    assert not legal(dest,w)
    def total(t):
        return sum(price[m] for m in t)
    assert total(dest)+1==total(x)
    outs=[]
    for t in y,z:
        b=min(losses(t[3],27)&up[a]&F)
        prior=(*t[:3],b,*t[4:])
        assert all(e&f==e for e,f in zip(dest,prior))
        assert total(t)==total(x)+1 and total(prior)==total(x)
        assert not legal(prior,w)
        outs.append(prior[3:])
    # Voluntary change at x where the previous physical answer still works.
    other = set(range(3,18))|{1,2,19,20}
    assert legal(y,w) and legal(x,w) and legal(x,other) and tag(other)[0]!=tag(w)[0]
    print("nineteen names",sorted(w),"direct",dest[3:],"earlier",outs,"change",tag(other))


if __name__=="__main__":
    root_tests()
    physical(families())
