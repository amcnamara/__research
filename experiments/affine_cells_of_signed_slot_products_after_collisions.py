"""Map old signed names into affine forms, one affine cell at a time.

Use every edge of the complete functional source. The audit uses the
known input chart. Neither public search nor count generation sees it.
"""
from collections import Counter
from functools import reduce
from itertools import product,combinations
from operator import xor

from mixing_the_slot_primaries_through_a_frozen_hub import (
    fixture,layout,chart,change,units,inverse,prod)
from twin_vacancies_on_the_actual_signed_slot_names import (
    ZERO,ONE,route,atom,polynomial,span,evaluate,restricted_names)


def rows(h):
    return list(product(range(h+1),range(h)))


def prefixes(h):
    """One multiplication and one binary addition per previous edge."""
    cost = 0
    result = []
    for i in range(h+1):
        P = ONE
        R = ONE
        for j in range(h):
            x = atom(i*h+j)
            new = prod(P^R,ONE^x)
            for k in range(j):
                new ^= prod(atom(i*h+k),x)
                cost += 1
            P = prod(P,ONE^x)
            R ^= x
            assert new==P^R
            cost += 1
        # Add the pigeon axiom P.
        result.append(R)
    return result,cost+h+1


def cell(h,pin,edges,L,target=None):
    _,old,_ = route(h,pin,edges,max_degree=h)
    inv = inverse(L)
    def affine(code):
        return reduce(xor,(old[i] for i in units(code>>1)),ONE if code&1 else ZERO)
    live = affine(inv[0])
    condition = ZERO if target is None else live^(ONE if target else ZERO)
    if target is not None:
        # slot zero is always one of the frozen slots, with first entry zero
        assert old[0]==ZERO and inv[0]&2
        old[0] = condition
    primary = [affine(t) for t in inv]
    if target is not None:
        assert primary[0]==(ONE if target else ZERO)
    return primary,condition


def mixed(f,edges):
    """Pairs from different rows and columns survive every collision."""
    out = []
    for t in f:
        if t.bit_count()==2:
            i,j = units(t)
            if all(a!=b for a,b in zip(edges[i],edges[j])):
                out.append((i,j))
        else:
            assert t.bit_count()<=1
    return out


def local(f,edges):
    assert not mixed(f,edges)
    return frozenset(t for t in f if t.bit_count()<=1)


def forbidden(P,C):
    """All old clauses are read literally, including already true pads."""
    for row in C:
        a,b,c = [P[abs(i)]^(ONE if i>0 else ZERO) for i in row]
        yield row,prod(prod(a,b),c)


def partial_obstruction(images,groups,base,E):
    # On the empty graph and its two singleton and one double extension,
    # this product has a nonzero second difference. No complete assignment
    # of the pigeons is used for this check.
    bad = []
    for row in groups[3]:
        u, = (abs(i) for i in row if abs(i) not in base)
        for i,j in mixed(images[u],E):
            a = 1<<i
            b = 1<<j
            values = [sum(t&v==t for t in images[u])%2 for v in (0,a,b,a+b)]
            assert sum(values)%2==1
            bad.append((u,E[i],E[j],values))
    return bad


def check(data,h,pin,kind):
    n,F,H,C,mark,keys,L = data
    E = rows(h)
    P,_ = prefixes(h)
    plain,_ = cell(h,pin,E,L)
    raw,groups,pad = restricted_names(C,keys,plain)
    witness = partial_obstruction(raw,groups,set(map(abs,keys)),E)
    distinct_bad = len({u for u,_,_,_ in witness})
    print('cross terms and distinct faulty gates',len(witness),distinct_bad,flush=True)
    if h==2:
        assert distinct_bad==dict(plain=0,hub=20,suffix=34,cross=2)[kind]
    if kind=='plain':
        assert not witness
    if kind in ['hub','suffix','cross'] and h>=2:
        assert witness
    if kind=='cross':
        print('cross-only obstruction',h,len(witness),min(witness),flush=True)
        return
    print('unconditioned',kind,h,pin,mark,len(C),len(raw),
          len(set(raw.values())),len(witness),min(witness,default=None),flush=True)
    del raw,groups
    cells = []
    for bit in ([0,1] if kind in ('hub','suffix') else [None]):
        primary,U = cell(h,pin,E,L,bit)
        # Differing affine representatives must agree on this cell.
        W = ONE^U
        assert all(not prod(W,x^y) for x,y in zip(primary,plain,strict=True))
        images,groups,pad = restricted_names(C,keys,primary)
        forms = {u:local(f,E) for u,f in images.items()}
        assert set(forms)=={abs(x) for row in C for x in row}
        normal = span(P+[U])
        dep = Counter()
        xor_rows = {}
        for i,j,k,v in groups['xor']:
            r = forms[i]^forms[j]^forms[k]^(ONE if v else ZERO)
            assert not normal(r)
            dep['residual'] += bool(r)
            xor_rows[i,j,k] = r
        for row,f in forbidden(forms,C):
            names = tuple(sorted(map(abs,row)))
            if names in xor_rows:
                r = xor_rows[names]
                assert not prod(f,ONE^r)
                dep['xor'] += 1
            else:
                assert valid_products(f,E)
                dep['local'] += 1
        assert dep['xor']==4*len(xor_rows) and dep['local']==7+3*len(groups[3])
        assert all(not prod(f,f^ONE) for f in forms.values())
        assert all(not mixed(f,E) for f in images.values())
        dep['all_forms'] = len(set(forms.values()))
        dep['with_bars'] = len(set(forms.values())|{ONE^f for f in forms.values()})
        dep['vars'] = len(forms)
        dep['linearized'] = sum(images[i]!=forms[i] for i in forms)
        print('cell',bit,dict(dep),flush=True)
        cells.append(W)
    assert reduce(xor,cells)==ONE


def valid_products(f,E):
    return all(any(E[i][0]==E[j][0] or E[i][1]==E[j][1]
                   for i,j in combinations(units(t),2)) for t in f)


if __name__=='__main__':
    for h in range(1,10):
        P,c = prefixes(h)
        assert c==(h+1)*(h*(h+1)//2+1)
    print('prefix identities through nine holes')
    for h in (1,2,3,4,6,8,16,26):
        data = fixture(pin=0,s=2*h+2,kind='suffix')
        n,F,H,C,mark,keys,L = data
        assert min(v.bit_count() for v in inverse(L))>=h*h+1
        print('compact',h,n,len(C),len({abs(i) for row in C for i in row}),flush=True)
        if h in (2,3,4):
            check(data,h,0,'suffix')
    for pin,sign in ((0,1),(1,1),(1,0)):
        check(fixture(pin=pin,sign=sign,s=6,kind='suffix'),2,pin,'suffix')
    for h,pin,sign,kind in [(1,p,b,'hub') for b in range(2) for p in range(2)]+[
            (2,0,0,'plain'),(2,0,0,'cross'),(2,0,0,'hub'),(2,1,0,'hub')]:
        check(fixture(pin=pin,sign=sign,s=2*h+2,kind=kind),h,pin,kind)
