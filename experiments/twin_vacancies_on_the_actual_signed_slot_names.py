"""Restrict all received clauses, including signed prefixes, to one graph.

The degree audit may use the generator's chart. The public proof may not.
Names in a restricted formula remain distinct until the last count.
"""
from collections import Counter,defaultdict
from functools import reduce
from itertools import combinations
from operator import xor

from checking_every_gate_on_the_exclusive_choice_pin import grouped,inverse
from local_prime_equations_for_a_first_public_prism_pair import pins
from two_families_of_odd_demands_on_the_same_slots import fixture,offered,rows

ZERO = frozenset()
ONE = frozenset({0})


def polynomial(terms):
    ans = set()
    for x in terms:
        ans.symmetric_difference_update((x,))
    return frozenset(ans)


def prod(a,b):
    return polynomial(i|j for i in a for j in b)


def atom(j):
    return frozenset({1<<j})


def units(a):
    while a:
        x = a&-a
        yield x.bit_length()-1
        a ^= x


def evaluate(terms,old):
    return reduce(xor,(reduce(prod,(old[j] for j in units(t)),ONE) for t in terms),ZERO)


def route(n,pin,edges,extra=False,*,freeze=(5,6),max_degree=3):
    """Return primary images on one graph. Left index first. The first six slots are special."""
    s = 2*(n+1)
    M,y,c = offered(3,extra,s,True)
    w = s+4
    v,F = rows(M+[[0,c]],y)
    old = [ZERO]*v
    if pin is not None:
        F.append({1<<(v-1),*([0] if pin else [])})
    if pin==1:
        # First five are the live assignment's real part.
        for i in range(5):
            old[i*w+s] = ONE
        old[-1] = ONE
        assert len(set(freeze))==2 and min(freeze)>=5
        free = sorted(set(range(5,len(M)))-set(freeze))
        for i in freeze:
            assert reduce(xor,old[i*w:(i+1)*w],ONE)==ONE
    else:
        for i in range(7):
            old[i*w+s+(i==2)+2*(extra and i==5)] = ONE
        free = list(range(7,len(M)))
    assert len(free)==2*n
    for e,(i,j) in enumerate(edges):
        assert 0<=i<=n and 0<=j<n
        for b in (0,1):
            u = free[b*n+j]*w+b*(n+1)+i
            assert not old[u]
            old[u] = atom(e)
    image = Counter(evaluate(f,old) for f in F)
    image.pop(ZERO,None)
    wanted = Counter()
    for i in range(n+1):
        E = [e for e,(u,_) in enumerate(edges) if i==u]
        assert 1<=len(E)<=max_degree
        wanted[polynomial([0]+[1<<j for j in E])] += 2
    for j in range(n):
        E = sorted((i,e) for e,(i,v) in enumerate(edges) if j==v)
        for k,(_,e) in enumerate(E[:-1]):
            wanted[polynomial((1<<e)|(1<<q) for _,q in E[k+1:])] += 2
    assert image==wanted
    # The two twins have one legal common vacancy. Occupancy mod four changes.
    a,b = free[0],free[n]
    oa,ob = (reduce(xor,old[i*w:(i+1)*w],ZERO) for i in (a,b))
    assert oa==ob
    return F,old,set(image)


def span(rows):
    pivots = {}
    def reduce_one(f):
        while f:
            k = max(f)
            if k not in pivots:
                break
            f ^= pivots[k]
        return f
    for row in rows:
        f = reduce_one(row)
        if f:
            pivots[max(f)] = f
    return reduce_one


def restricted_names(C,keys,primary):
    """Reconstruct private wires from their received parity paths."""
    fixed = pins(C)
    assert len(fixed)==3
    groups = grouped(C,fixed)
    images = {abs(u):v^(ONE if u<0 else ZERO) for u,v in zip(keys,primary,strict=True)}
    K = set(images)
    images.update({i:ONE if b else ZERO for i,b in fixed.items()})
    def lit(a):
        return images[abs(a)] ^ (ONE if a<0 else ZERO)
    pairs = set()
    for R in groups[3]:
        z, = (i for i in R if abs(i) not in K)
        a,b = (-i for i in R if i!=z)
        assert abs(z) not in images
        images[abs(z)] = prod(lit(a),lit(b)) ^ (ONE if z<0 else ZERO)
        pairs.update((frozenset((-z,a)),frozenset((-z,b))))
    assert pairs==set(map(frozenset,groups[2]))
    waiting = defaultdict(list)
    todo = list(groups['xor'])
    while todo:
        row = todo.pop()
        a,b,c,d = row
        unknown = [i for i in (a,b,c) if i not in images]
        if not unknown:
            continue
        if len(unknown)>1:
            waiting[unknown[0]].append(row)
            waiting[unknown[1]].append(row)
            continue
        x, = unknown
        images[x] = reduce(xor,(lit(u) for u in (a,b,c) if u!=x),ONE if d else ZERO)
        todo.extend(waiting.pop(x,[]))
    assert set(images)=={abs(i) for row in C for i in row}
    assert 7+3*len(groups[3])+4*len(groups['xor'])==len(C)
    return images,groups,fixed


def audit(data,n,pin,edges,extra=False):
    v,F,H,C,mark,keys,L = data
    raw,old,rows_used = route(n,pin,edges,extra)
    assert F==raw and len(old)==v
    inv = inverse(L)
    primary = [evaluate([0]*int(i&1)+[1<<j for j in units(i>>1)],old) for i in inv]
    for u,y in zip(L,old,strict=True):
        assert reduce(xor,(primary[j] for j in units(u>>1)),ONE if u&1 else ZERO)==y
    normal = span(rows_used)
    assert all(not normal(evaluate(f,primary)) for f in H)
    images,groups,fixed = restricted_names(C,keys,primary)
    for p in images.values():
        assert all(t.bit_count()<=2 for t in p)
        assert prod(p,p)==p
        assert not prod(p,p^ONE) and prod(p^ONE,p^ONE)==p^ONE
    X = set()
    for a,b,c,d in groups['xor']:
        X.add((a,b,c))
        assert not normal(images[a]^images[b]^images[c]^(ONE if d else ZERO))
    had = Counter()
    for row in C:
        factors = [images[abs(i)]^(ONE if i>0 else ZERO) for i in row]
        f,g,h = factors
        value = prod(prod(f,g),h)
        if tuple(sorted(map(abs,row))) in X:
            assert not normal(f^g^h)
            assert value==prod(prod(f,g),f^g^h)
            had['xor']+=1
            had['nonzero']+=bool(value)
        else:
            assert not value
            had['other']+=1
    assert had['xor']==4*len(X) and had['nonzero']
    print('restriction',n,pin,mark,len(C),len(images),len(groups[3]),len(X),
          len(set(images.values())),dict(had),flush=True)
    return images,groups


def cycles(n):
    return sorted({(i,(i+j)%n) for i in range(n+1) for j in range(3)})


if __name__=='__main__':
    for n in (1,2,3,4,6,10,16,24,40):
        for pin in (None,0,1):
            for extra in (False,True):
                route(n,pin,cycles(n),extra)
                if pin==1:
                    route(n,pin,cycles(n),extra,freeze=(5+2*n,6+2*n))
    print('54 direct restrictions and 18 further target locations',flush=True)
    for sign in (0,1):
        for pin in (0,1):
            audit(fixture(3,pin,sign,s=4,neutral=True),1,pin,cycles(1))
