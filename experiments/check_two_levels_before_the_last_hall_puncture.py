"""Earlier Hall intersections and guard tests, using the original 36 vertex names."""

from collections import Counter
from functools import cache
from itertools import combinations, product

D, P, Q, F = 508, 510, 509, 511
X = set(product((P,Q), repeat=5))
E = {(P,P,P,P,i) for i in (P,Q)}
KEEP = X-E


def cross(w):
    return sum(1 << (3*i+j) for i,j in product(range(3),repeat=2)
               if w>>i&1 and w>>(j+3)&1)


def local(m):
    return {w for w in range(64) if w.bit_count()==4 and not cross(w)&~m}


@cache
def name(block, w):
    rows = [3*block+j for j in range(3) if w>>j&1] + list(range(3*block+3,18))
    cols = list(range(3*block)) + [3*block+j for j in range(3) if w>>(j+3)&1]
    assert len(rows)+len(cols)==19
    return sum(1<<r for r in rows)+sum(1<<(18+c) for c in cols)


@cache
def required(v):
    assert v.bit_count()==19
    return sum(1<<(18*r+c) for r in range(18) if v>>r&1
               for c in range(18) if v>>(18+c)&1)


@cache
def graph(m):
    assert len(m)==6
    return sum(1<<(18*r+c) for r,c in product(range(18),repeat=2)
               if r//3>c//3 or r//3==c//3 and m[r//3]>>(3*(r%3)+c%3)&1)


def domination(table):
    hits = Counter()
    for g,(h,v) in table.items():
        assert not required(v)&~graph(g)
        for t,(l,w) in table.items():
            if graph(t)&~graph(g)==0:
                assert l+(v!=w)<=h, (g,t,h,l,v,w)
                hits["all"]+=1
                if v!=w and not required(v)&~graph(t):
                    hits["voluntary"]+=1
    return hits


def payment(V):
    # A pair cylinder must contain only paid prefixes.
    assert V <= KEEP
    for i,j in combinations(range(5),2):
        assert len({(x[i],x[j]) for x in V}) < 4


def boundary():
    for first,loss,w,other in ((P,502,46,54),(Q,381,54,46)):
        z = (first,P,P,Q)
        x,y = z+(P,),z+(Q,)
        a = (D,)*5+(F,)
        r = z+(D,F)
        t = (loss,)+z[1:]+(D,P)
        assert graph(x+(F,))&graph(y+(F,))==graph(r)
        assert graph(t)&~graph(a) and graph(a)&~graph(t)
        assert {v for v in KEEP if not graph(t)&~graph(v+(P,))}=={x,y}
        W,U,H = name(0,w),name(0,other),name(5,57)
        assert required(W)&~graph(t) and not required(U)&~graph(t)
        assert all(required(H)&~graph(y+(s,)) for s in (P,Q))
        payment({x,y})
        # Both unpaid. At r choose U at 27. It remains legal on a.
        # W is unavailable on t. Both incomparable lower graphs reach 26.
        free = {a:(26,W),r:(27,U),t:(26,U),x+(F,):(27,U),y+(F,):(27,U),
                x+(P,):(26,U),y+(P,):(26,U)}
        free.update({v+(F,):(27,H) for v in KEEP-{x,y}})
        old = domination(free)
        assert old["voluntary"]>0
        payment({x})
        # Pay y. A compatible assignment exists if a takes U too.
        mixed = free | {y+(F,):(27,H),r:(26,U),a:(26,U)}
        assert domination(mixed)["all"]==old["all"]
        # Try every real reply at r of height 26 or 27.
        options = set()
        for h in (26,27):
            for v,word in menu(r).items():
                if h+(word!=H)>27 or h+(word!=U)>27:
                    continue
                if 26+(word!=U)>h:
                    continue
                options.add((h,v))
        assert options == {(26,U)}
        legal_base = {v for v,choice in menu(a).items() if choice==U}
        assert legal_base=={U}
        # Pay by capping at 26 instead of reporting H. The same U is forced.
        assert domination(mixed | {y+(F,):(26,U)})["all"]==old["all"]
        assert old==Counter(all=75,voluntary=31)
        print(first,loss,W,U,old,len(options))


def extract(v):
    rows = [i for i in range(18) if v>>i&1]
    cols = [i for i in range(18) if v>>(18+i)&1]
    b = min(rows)//3
    assert b == max(cols)//3
    here = [i%3 for i in rows if i//3==b] + [3+i%3 for i in cols if i//3==b]
    assert len(here)>=4
    return name(b,sum(1<<j for j in here[:4]))


@cache
def menu(m):
    # A nineteen-set uses at least four in its decisive block.
    # Enumerate also five and six, and every possible shortage outside.
    g = graph(m)
    answer = {}
    for b in range(6):
        own = [3*b+j+18*s for s in range(2) for j in range(3)]
        ext = list(range(3*b+3,18))+list(range(18,18+3*b))
        for n in (4,5,6):
            for inner in combinations(own,n):
                for outer in combinations(ext,19-n):
                    v = sum(1<<i for i in inner+outer)
                    if not required(v)&~g:
                        answer[v] = extract(v)
    assert set(answer.values())=={name(b,w) for b,g0 in enumerate(m) for w in local(g0)}
    assert all(v==answer[v] for v in answer if answer[v] in
               (name(0,46),name(0,54),name(5,57)))
    return answer


def ranks():
    # All deletions losing a name lie below a single required-cell deletion.
    scores=[]
    for m in range(512):
        values = [1+max(scores[m^(1<<j)] for j in range(9) if cross(w)>>j&1)
                  for w in local(m)]
        scores.append(min(values,default=0))
        assert all(scores[m^(1<<j)]<=scores[m] for j in range(9) if m>>j&1)
    assert [scores[m] for m in (F,P,Q,D,506,502,381)]==[5,4,4,4,4,4,4]
    assert len(local(P)|local(Q))==12
    for m,w in ((P,54),(Q,46)):
        same = [g for g in range(m+1) if not g&~m and scores[g]==4]
        assert set.intersection(*map(local,same))=={w}
    assert not set.intersection(local(P)|local(Q),*(local(g) for g in (506,502,381)))
    print("raw menus, size and extracted",[(m,len(menu((m,)*6)),len(set(menu((m,)*6).values())))
                                          for m in (F,P,Q,D,506,502,381)])


def relaxed():
    code = '------01------011101--01110100010000--00000000000000000000000000'
    words = {v:name(0,(46,54)[int(c)])
             for v,c in zip(product((P,Q),repeat=6),code,strict=True) if c!='-'}
    assert len(words)==48
    V = KEEP - {v[:5] for v in words}
    payment(V)
    assert len(V)==6
    terminals = [x+(s,) for x in KEEP for s in (P,Q)]
    A,B = name(0,46), name(0,54)
    possible = (A,B,None)
    costs = Counter()
    examples = {}
    for axes in combinations(range(6),3):
        for fix in [None]+[(j,u) for j in range(6) if j not in axes for u in (506,502,381)]:
            scores = Counter()
            witnesses = []
            for values in product((P,Q), repeat=3):
                m = [D]*6
                for j,v in zip(axes,values):
                    m[j]=v
                if fix: m[fix[0]]=fix[1]
                g = graph(tuple(m))
                below = [x for x in terminals if g&~graph(x)==0]
                labels = {words[x] for x in below if x in words}
                if len(labels)>1 or any(required(v)&~g for v in labels):
                    continue
                scores['paid']+=1
                if axes==(1,2,5) and fix in (None,(0,502)):
                    assert len(labels)==1 and any(x not in words for x in below)
                    witnesses.append((''.join('1' if j==P else '2' for j in values), next(iter(labels))))
                for w in possible:
                    if not labels or all(x in words for x in below) or labels=={w}:
                        scores[w]+=1
            assert scores['paid']>=2
            legal = tuple(w for w in possible if scores[w]>=2)
            costs[legal]+=1
            if witnesses:
                examples[fix] = witnesses
    assert costs==Counter({(A,B,None):158, (A,):36, (B,):4, (A,B):2})
    assert examples=={None:[('111',A),('121',A)],
                      (0,502):[('112',B),('122',B),('212',B)]}
    print("unchanged paid tests, admissible W, two settings",sum(costs.values()),costs,examples)


if __name__=="__main__":
    ranks()
    boundary()
    relaxed()
