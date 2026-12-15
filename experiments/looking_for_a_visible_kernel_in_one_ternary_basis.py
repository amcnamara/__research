"""Search connected changes to an unpinned choice. A decline is not a negative."""

from collections import Counter
from itertools import combinations
import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def bits(x):
    while x:
        i=x.bit_length()-1
        yield i
        x ^= 1<<i


def support(r):
    return r[0]|r[1]


def drop(r):
    return r[0]>>1,r[1]>>1


def response(base, lines, chosen, pin):
    n=len(chosen)
    B={}
    def high(r):
        p,q=drop(r)
        return p<<n,q<<n
    for r in base:
        f.add(B,high(r))
    for j,k in enumerate(chosen):
        assert f.add(B,f.plus(high(lines[k]),f.L(j,-1)))>=n
    assert len(B)==2*n
    def form(r):
        p,w=f.reduce_row(B,high(r))
        assert p<n
        return w
    origin=f.solution(base+[lines[i] for i in chosen])
    assert origin
    return ([form(lines[i^1]) for i in chosen],form(pin),
            [f.value(lines[i^1],origin) for i in chosen],f.value(pin,origin))


def visible(A,p,S):
    # Restrict the other forms to S. The pin is outside their row span.
    B={}
    for i in bits(S):
        a,b=A[i]
        f.add(B,(a&S,b&S))
    u,v=p
    return len(B)==S.bit_count()-1 and f.add(B,(u&S,v&S))>=0


def affine(A,p,b,d,S):
    # At a minimal support the pin and changed rows fix every trit.
    B={}
    for i in bits(S):
        a,v=A[i]
        f.add(B,f.plus(((a&S)<<1,(v&S)<<1),f.L(0,b[i])))
    u,v=p
    f.add(B,f.plus(((u&S)<<1,(v&S)<<1),f.L(0,d)))
    return 0 not in B and len(B)==S.bit_count()


def neighbours(A):
    N=[support(r) for r in A]
    for j,r in enumerate(A):
        for i in bits(support(r)):
            N[i] |= 1<<j
    return N


def masks(A,p,cap):
    n=len(A)
    N=neighbours(A)
    # Each connected part of a minimal support touches the pin.
    layer={1<<i for i in bits(support(p))}
    k=min(n//2,cap)
    for d in range(1,k+1):
        yield from sorted(layer)
        if d<k:
            H=set()
            for S in layer:
                adj=0
                for i in bits(S):
                    adj |= N[i]
                H.update(S | (1<<j) for j in bits(adj & ~S))
            layer=H


def active(N,p):
    touched=pending=support(p)
    while pending:
        i=pending.bit_length()-1
        pending ^= 1<<i
        pending |= N[i] & ~touched
        touched |= N[i]
    return touched


def search(E, data, request, log, cap=3):
    rows=list(f.port_rows(E,data))
    C,L=f.equations(rows)
    n=len(data)
    if len({i for _,P,_ in data for i in P})!=2*n:
        return None
    B={}
    for r in C:
        f.add(B,drop(r))
    if len(B)!=n:
        return None
    if f.solution(C) is None:
        return False
    ei=next(((e,x) for _,P,_ in data for e in P[2:]
             for (x,y),t in E[e][2].items() if t==request),None)
    if ei is None:
        return None
    e,x=ei
    pin=f.plus(f.L(e+1),f.L(0,-x))
    if f.solution(C+[pin]) is None:
        return False
    I,_=f.choose(C,L)
    if len(I)!=n:
        return None
    attempts=Counter()
    charts=[]
    for rev in range(2):
        chosen=[i^rev for i in I]
        A,p,b,d=response(C,L,chosen,pin)
        if d==0:
            sol=f.solution(C+[L[i] for i in chosen])
            log.append(("base",n,rev))
            return f.lift(E,data,rows,sol)
        charts.append((chosen,A,p,b,d,neighbours(A)))
    U=[active(N,p) for _,_,p,_,_,N in charts]
    assert U[0]==U[1]
    size=U[0].bit_count()
    opposite=[[],[]]
    for rev,S in both(charts,min(cap,size//2)):
        attempts[rev,S.bit_count()]+=1
        chosen,A,p,b,d,N=charts[rev]
        if not any(b):
            if not visible(A,p,S):
                continue
        elif not affine(A,p,b,d,S):
            if not affine(A,p,b,-d,S):
                continue
            forbidden=S
            for i in bits(S):
                forbidden |= N[i]
            R=next((T for T in opposite[rev] if not T & forbidden),None)
            if R is None:
                opposite[rev].append(S)
                continue
            log.append(("two",sorted(bits(S)),sorted(bits(R))))
            S |= R
        sel=[k^((S>>j)&1) for j,k in enumerate(chosen)]
        sol=f.solution(C+[pin]+[L[i] for i in sel])
        assert sol
        J=f.lift(E,data,rows,sol)
        assert request in J
        log.append(("word",n,rev,sorted(bits(S)),attempts.total()))
        return J
    log.append(("end",n,size,sorted(attempts.items())))
    return False if cap>=size//2 else None


def both(charts,cap):
    from heapq import merge
    def gen(j):
        for S in masks(*charts[j][1:3],cap):
            yield S.bit_count(),j,S
    for _,j,S in merge(gen(0),gen(1)):
        yield j,S


def read(C,literal,log=None,*,cap=3):
    if log is None:
        log=[]
    try:
        model=f.RainbowSource(C)
    except ValueError:
        return None
    rare={s.sites[b.bit_length()-1]*(-1 if m & b else 1):i
          for i,(s,(b,m)) in enumerate(zip(model.source.cores,model.local))}
    if literal not in rare:
        return None
    R=f.identify(model.triples,parallel=True)
    if R is None:
        return None
    sides,E=R
    for P in partitions(sides,E):
        count,D=frames(E,P)
        if not count:
            continue
        J=search(E,D,rare[literal],log,cap)
        if J is False:
            return False
        if J:
            W=model.old_word(J,pay=False)
            assert W[abs(literal)]==int(literal>0)
            assert all(any(W[abs(x)]==int(x>0) for x in row) for row in C)
            return W
    return None
