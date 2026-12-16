"""One public parity with no supplied base word or polarity information.

The reader takes just proper signed rows, the number of names and fair
bits. Only the scorer has the two words and the intended chart.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel, shorten
from choosing_a_single_parity_from_masked_trigger_products import bit, parity
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis
from recovering_a_witness_from_an_unsigned_public_duration import ok
from testing_public_exchange_directions_after_hidden_gates import unique


def upper(m):
    return list(combinations_with_replacement(range(m),2))


def chart(n,rows):
    """Recover the loops of a complete graph from shared scope names."""
    binary,triples=shorten(rows)
    hidden=set(abs(t) for c in binary for t in c)
    cells=set(range(1,n+1))-hidden
    bypair=defaultdict(Counter)
    for row in triples:
        c=sorted(map(abs,row))
        p=tuple(t for t in c if t in cells)
        if len(p)==2:
            bypair[p][next(t for t in c if t not in cells)]+=1
    if 2*len(bypair)!=len(cells)*(len(cells)-1):
        return
    near=defaultdict(set)
    for (s,t),counts in bypair.items():
        pattern=sorted(counts.values())
        if pattern==[2,2]:
            near[s].add(t)
            near[t].add(s)
        elif pattern!=[1,1,1,1]:
            return
    least=min((len(near[s]) for s in cells),default=0)
    loops=sorted(s for s in cells if len(near[s])==least)
    m=len(loops)
    if m<2 or least!=m-1 or 2*len(cells)!=m*(m+1):
        return
    col={v:i for i,v in enumerate(loops)}
    entry={(i,i):v for i,v in enumerate(loops)}
    for s in cells-set(loops):
        k=tuple(sorted(col[t] for t in near[s] if t in col))
        if len(k)!=2 or k in entry:
            return
        entry[k]=s
    for p,q in combinations(entry,2):
        if (entry[q] in near[entry[p]])!=bool(set(p)&set(q)):
            return
    return m,entry


def mask(entry,a,b):
    value=0
    for (i,j),t in entry.items():
        v=(a>>i)&(b>>j)
        v^=((a^b)>>i) if i==j else (a>>j)&(b>>i)
        if v&1:
            value|=bit(t)
    return value


def choose(n,rows,bits):
    info=chart(n,rows)
    if info:
        m,entry=info
        a,b=bits(m),bits(m)
        if a and b and a!=b:
            return mask(entry,a,b)
    return bits(n)


def draw(m,r,rng):
    while True:
        cols=[rng.getrandbits(m) for _ in range(r)]
        if len(basis(cols))==r:
            break
    return [sum(((c>>i)&1)<<j for j,c in enumerate(cols)) for i in range(m)]


def source(V,base):
    m=len(V)
    P=upper(m)
    M=len(P)
    D=sum(parity(V[i]&V[j])<<z for z,(i,j) in enumerate(P))
    assert D
    copies=(2*M)//8+1
    pad=8*copies
    F=[tuple(v+(8*i if v>0 else -8*i) for v in row)
       for i in range(copies) for row in unique()]
    x=sum(85<<(8*i) for i in range(copies))
    B=[(i+1) if ((x^base)>>i&1)==0 else -i-1 for i in range(M)]
    A=[(i+1) if ((x^(D<<M))>>i&1)==0 else -i-1 for i in range(M,2*M)]
    T=list(range(pad+1,pad+1+M))
    n=pad+M

    def read(t):
        return int(bool(x&bit(t))^(t<0))

    def new(value):
        nonlocal n,x
        n+=1
        x|=value<<(n-1)
        return n

    def binary(a,b):
        # Even the last payload name has a distinct padding position.
        spare=pad if pad not in (abs(a),abs(b)) else 1
        assert spare not in (abs(a),abs(b))
        F.extend([(a,b,spare),(a,b,-spare)])

    def conj(a,b):
        c=new(read(a)&read(b))
        F.append((-a,-b,c))
        binary(-c,a)
        binary(-c,b)
        return c

    def xor(a,b):
        c=new(read(a)^read(b))
        F.extend([(a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)])
        return c

    for i,t in enumerate(T):
        F.extend([(A[i],-t,B[i]),(A[i],t,-B[i])])
    for i,j in combinations(range(M),2):
        common=bool(set(P[i])&set(P[j]))
        c=xor(B[i],B[j])
        d=conj(A[i],A[j])
        s,t=T[i],T[j]
        for z,u in ((-c,-t),(c,t)):
            h=conj(d,z)
            g=h if common else conj(d,z)
            F.extend([(-h,s,u),(-g,-s,-u)])
    # Give all common names a binary occurrence. New aliases already have one.
    for v in range(1,n+1):
        if v not in T:
            a=new(read(v))
            binary(a,-v)
            binary(-a,v)
    X=x|(base<<pad)
    Y=X^(D<<pad)
    assert all(len(set(map(abs,c)))==len(c)==3 for c in F)
    assert ok(F,X) and ok(F,Y)
    return n,F,(X,Y),dict(zip(P,T))


def compressed(entry,m,x):
    Z=[0]*m
    for (i,j),t in entry.items():
        if bit(t)&x:
            Z[i]|=1<<j
            Z[j]|=1<<i
    return Z


def score(Z):
    """All ordered independent random masks. Collapsing the inner sum
    over b avoids materializing a quadratic-size table of masks."""
    q=1<<len(Z)
    diag=sum((v&(1<<i)) for i,v in enumerate(Z))
    assert diag
    wins=0
    for a in range(1,q):
        live=sum(parity(v&a)<<i for i,v in enumerate(Z))^diag
        const=parity(diag&a)
        wins+=q//2 if live else q*const
        wins-=const+(const^parity(live&a))
    return wins


def signed(m,r,rng):
    n,F,(x,y),true=source(draw(m,r,rng),rng.getrandbits(m*(m+1)//2))
    cols,H=rename(n,F,rng)
    cut=choose(n,H,rng.getrandbits)
    k,entry=chart(n,H)
    assert k==m
    X,Y=(relabel(v,cols) for v in (x,y))
    assert ok(H,X) and ok(H,Y)
    diag={abs(cols[t]):i for (i,j),t in true.items() if i==j}
    perm=[diag[entry[i,i]] for i in range(k)]
    assert all(t==abs(cols[true[tuple(sorted((perm[i],perm[j])))]])
               for (i,j),t in entry.items())
    Z=compressed(entry,m,X^Y)
    assert len(basis(Z))==r
    q=1<<m
    wins=score(Z)
    total=(q-1)*(q-2)
    assert total-2*wins==(-1)**r*((q*q)>>r)+2
    for _ in range(200):
        a,b=rng.getrandbits(m),rng.getrandbits(m)
        out=parity(mask(entry,a,b)&(X^Y))
        assert out==sum(parity(z&b)*(a>>i&1)+((z&(a^b))>>i&1)
                       for i,z in enumerate(Z))%2
    if m<=5:
        assert wins==sum(parity(mask(entry,a,b)&(X^Y))
                         for a in range(1,q) for b in range(1,q) if a!=b)
    print(m,r,n,len(F),wins,total,parity(cut&(X^Y)),flush=True)


if __name__=="__main__":
    print("side rank names clauses independent-wins independent-total pilot")
    rng=Random(21863)
    for setting in [(4,1),(4,2),(5,3),(8,3),(8,4),(10,4),(12,5)]:
        signed(*setting,rng)
    assert chart(3,[(1,2,3)]) is None
