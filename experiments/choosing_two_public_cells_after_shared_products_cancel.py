"""A bounded public chooser on signed ternaries. No witness or chart input.

Each row we use is available in binary polynomial calculus through
degree three. We derive only a subset of its affine consequences.
"""
from functools import lru_cache
from itertools import combinations

from adding_a_local_correction_to_a_public_parity import Cut
from short_changes_on_all_signed_rows_of_the_public_walk import incidence
from using_one_visible_change_to_correct_the_diagonal import guards


@lru_cache(None)
def vanishing(mask):
    """Bit j set in mask means assignment j violates some ternary."""
    points = [i for i in range(8) if not mask >> i & 1]
    if not points:
        raise ValueError
    result = []
    for c in range(1,8):
        bits = {(c & x).bit_count() & 1 for x in points}
        if len(bits)==1:
            result.append((c,bits.pop()))
    return result


def insert(rows,S):
    while S:
        j = max(S)
        if j==0:
            raise ValueError('inconsistent local proof')
        if j not in rows:
            rows[j] = S
            return
        S ^= rows[j]


def implications(H):
    absent = {}
    for t in H:
        c = sorted(t,key=abs)
        scope = tuple(map(abs,c))
        mask = sum((u<0)<<j for j,u in enumerate(c))
        absent[scope] = absent.get(scope,0) | (1<<mask)
    spans,binary = {},set()
    for scope,mask in absent.items():
        for c,constant in vanishing(mask):
            S = {x for j,x in enumerate(scope) if c>>j&1}
            if constant:
                S.add(0)
            insert(spans,S)
        for j in range(3):
            z = mask & (mask >> (1<<j)) & (85,51,15)[j]
            while z:
                i = (z&-z).bit_length()-1
                z &= z-1
                binary.add(tuple(-x if i>>p&1 else x
                                 for p,x in enumerate(scope) if p!=j))
    products = []
    for scope,mask in absent.items():
        while mask:
            i = (mask&-mask).bit_length()-1
            mask &= mask-1
            c = [x if i>>p&1 else -x for p,x in enumerate(scope)]
            for j in range(3):
                if all((c[min(j,z)],c[max(j,z)]) in binary
                       for z in range(3) if z!=j):
                    products.append((-c[j],c[(j+1)%3],c[(j+2)%3]))
    return spans,products


def expressions(n,spans):
    forms = [{0}]
    for i in range(1,n+1):
        if i not in spans:
            forms.append({i})
        else:
            S = set()
            for j in spans[i]:
                if j!=i:
                    S ^= forms[j]
            forms.append(S)
    return forms


def product(n,A,B):
    C = set()
    for i in A:
        for j in B:
            a,b = min(i,j),max(i,j)
            t = b if a in (0,b) else a*(n+1)+b
            if t in C:
                C.remove(t)
            else:
                C.add(t)
    return C


def screen(n,H):
    """Return all loops whose change has not been proved zero.

    The length trace records the number of independent affine rows
    at entry to each iteration, before combining the nonlinear rows.
    """
    loops = incidence(n,H)
    changes = guards(loops,H)
    assert len(loops)==len(changes) and len(loops)>=4
    assert set(loops).isdisjoint(map(abs,changes))
    spans,products = implications(H)
    history = []
    for _ in range(n+1):
        history.append(len(spans))
        forms = expressions(n,spans)
        def read(x):
            return forms[abs(x)] ^ ({0} if x<0 else set())
        pairs = {}
        for z,x,y in products:
            insert(pairs,product(n,read(x),read(y)) ^ read(z))
        for j,line in pairs.items():
            if j<=n:
                insert(spans,line)
        if len(spans)==history[-1]:
            return tuple((t,v) for t,v in zip(loops,changes,strict=True)
                         if read(v)),history
    raise AssertionError


def either(A,B):
    """The two outputs differ iff at least one of these loops changes."""
    (i,d),(j,_) = A,B
    return Cut((1<<(i-1)) | (1<<(j-1)), (abs(d)-1,j-1), 8 if d>0 else 4)


def choose(n,H,bits):
    try:
        active,_ = screen(n,H)
        if len(active)>=2:
            options = list(combinations(active,2))
            count = len(options)
            return either(*options[bits(count.bit_length()+2*n.bit_length()) % count])
    except (AssertionError,ValueError,IndexError,KeyError):
        pass
    return Cut(bits(n),(),0)
