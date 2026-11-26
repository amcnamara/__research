"""Finite checks for the ordinary CE quotient, fiber traces and section identities."""
from itertools import product
from math import lcm
from cyclic_euler_norms import addexps, bits, compile_cyclic, Field, frob, gcdbin, order, primes, times


def mul(f,g):
    if f.bit_count()>g.bit_count():
        f,g=g,f
    result=0
    for i in bits(f):
        result ^= g << i
    return result


def divide(a,b):
    quotient=0
    while a and a.bit_length()>=b.bit_length():
        j=a.bit_length()-b.bit_length()
        quotient ^= 1<<j
        a ^= b<<j
    return quotient,a


def binpow(a,k,one,multiply):
    result=one
    while k:
        if k&1:
            result=multiply(result,a)
        a=multiply(a,a)
        k//=2
    return result


def cyclic(f,L):
    return addexps(i%L for i in bits(f))


def active(p,b):
    E=(1<<p)-1
    B=addexps(sorted({j*j%p for j in range(1,p)}))
    return times(E^1, B^1^b, p)


def lift(poly,p,L):
    return addexps((L//p)*i for i in bits(poly))


def short_trace(f,L,d,ps,r,word,clauses):
    sums=[active(p,b) for p,b in zip(ps,word)]
    coeff=0
    for e in bits(f):
        if not e%2: continue
        if all(sums[j] >> ((-e*pow(L//p,-1,p)) % p) & 1 for j,p in enumerate(ps)):
            coeff ^= 1<<((e*pow(L//r,-1,r))%r)
    violations=[0]*len(ps)
    for clause in clauses:
        violations.append(int(not any(word[abs(v)-1]==int(v>0) for v in clause)))
    tag=addexps(i%r for i,b in enumerate(violations) if b)
    mult=lambda a,b: times(a,b,r)
    inv=binpow(tag,2**d-2,1,mult)
    weight=times(2,(1<<r)-2,r)
    return times(times(coeff,inv,r),weight,r)&1


def actual_quotients():
    cases=[(1,[(1,),(-1,)]),(1,[()]),(1,[(),(1,)]),(2,[(2,),(-2,)]),(2,[(),(1,-2)])]
    ntraces=0
    for n,clauses in cases:
        f,L,d,scale=compile_cyclic(n,clauses)
        B=(1<<L)|1
        numerator=binpow(f,2**d-1,1,mul)^1
        Q,rem=divide(numerator,B)
        assert not rem and mul(Q,B)==numerator
        inverse=binpow(f,2**d-2,1,lambda a,b: times(a,b,L))
        xfder=addexps(e for e in bits(f) if e%2)
        assert cyclic(Q,L)==times(xfder,inverse,L)
        ps=[7,23][:n]
        r=L
        for p in ps:r//=p
        for word in product(range(2),repeat=n):
            weight=times(lift(2,r,L),lift((1<<r)-2,r,L),L)
            for p,b in zip(ps,word):
                weight=times(weight,lift(active(p,b),p,L),L)
            full=times(weight,cyclic(Q,L),L)&1
            assert full==short_trace(f,L,d,ps,r,word,clauses)
            assert L-(gcdbin(weight,B).bit_length()-1)==scale
            # Direct Hankel elimination on small cases.
            if L<=40:
                moments=[(weight>>((-i)%L))&1 for i in range(L)]
                piv={}
                for i in range(L):
                    row=addexps(j for j in range(L) if moments[(i+j)%L])
                    while row and row.bit_length() in piv:row^=piv[row.bit_length()]
                    if row:piv[row.bit_length()]=row
                assert len(piv)==scale
            ntraces+=1
    return len(cases),ntraces


def modular_power(poly,k,mod):
    return binpow(poly,k,1,lambda a,b: divide(mul(a,b),mod)[1])


def irreducible(poly):
    d=poly.bit_length()-1
    a=2
    for j in range(1,d+1):
        a=divide(mul(a,a),poly)[1]
        if j<=d//2 and gcdbin(a^2,poly)!=1:
            return False
    return a==2


def field_eval(F,poly,x):
    val=0
    for j in reversed(range(poly.bit_length())):
        val=F.mul(val,x)^((poly>>j)&1)
    return val


def check_section():
    f,L,d,_=compile_cyclic(1,[(1,),(-1,)])
    D=lcm(order(7),d)
    modulus=next((1<<D)|k for k in range(1,1<<D,2) if irreducible((1<<D)|k))
    field=Field(modulus)
    def pw(a,k):return binpow(a,k,1,field.mul)
    def primitive(p):
        return next(result for t in range(2,field.q) if (result:=pw(t,(field.q-1)//p))!=1)
    r=L//7
    g=primitive(r)
    z=primitive(7)
    b=addexps((1,2,4))
    left,right=z,pw(z,3)
    if field_eval(field,b,left):left,right=right,left
    section=(pw(left,pow(L//7,-1,7)),pw(right,pow(L//7,-1,7)))
    tag=pw(g,pow(L//r,-1,r))
    H=binpow(f,2**d-1,1,mul)^1
    Q,rem=divide(H,(1<<L)|1)
    assert not rem
    for u in range(50):
        T=field.mul(tag,section[0]^field.mul(section[0]^section[1],u))
        val=field_eval(field,f,T)
        assert pw(val,2**d-1)^field.mul(pw(T,L)^1,field_eval(field,Q,T))==1
        if u<=1:
            assert pw(T,L)==1 and field_eval(field,b,pw(T,L//7))==u
            assert val==(g if u==0 else pw(g,2))
        a,b0,c,e=section[0],section[1],g,z
        J=lambda a,b:a^field.mul(a^b,u)
        discrepancy=field.mul(J(a,b0),J(c,e))^J(field.mul(a,c),field.mul(b0,e))
        assert discrepancy==field.mul(field.mul(a^b0,c^e),field.mul(u,u)^u)
    return D


def hidden_orbits():
    orbits=[]
    for p in (31,127):
        squares={j*j%p for j in range(1,p)}
        remaining=squares.copy()
        blocks=[]
        while remaining:
            first=min(remaining);cur=first;block=[]
            while cur in remaining:
                block.append(cur);remaining.remove(cur);cur=2*cur%p
            blocks.append(set(block))
        assert len(blocks)>=3 and all(len(a)%2 for a in blocks)
        orbits.append(blocks[:2])
    for table in range(16):
        parity=0
        for x in range(1,31):
            for y in range(1,127):
                a=next((i for i,s in enumerate(orbits[0]) if x in s),None)
                b=next((i for i,s in enumerate(orbits[1]) if y in s),None)
                if a is not None and b is not None:
                    parity^=(table>>(a+2*b))&1
        assert parity==table.bit_count()%2
    return [[len(b) for b in pair] for pair in orbits]


if __name__=="__main__":
    print("Ordinary quotients and active fiber traces:",actual_quotients())
    print("Boolean section with 50 field evaluations, compositum degree:",check_section())
    print("Hidden orbit sizes in fixed primitive classes; all 16 tables checked:",hidden_orbits())
