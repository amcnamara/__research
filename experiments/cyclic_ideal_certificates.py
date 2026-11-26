"""Recover violation bits from one tag norm and evaluate formal quotient circuits."""
from itertools import product
from math import prod

from cyclic_euler_norms import (addexps, bits, compile_cyclic, order, primes, shift, times)
from abelian_longitude_programming import field_mul, power


def representative_power(i,r):
    e = i % r
    return (1<<(r-1))-1 if e==r-1 else 1<<e


def projectors(r,m):
    d = order(r)
    mask = (1<<r)-1
    pivots = {}
    for k,j in product(range(d),range(r-1)):
        col = sum(representative_power(j+(i<<k),r) << (i*(r-1)) for i in range(m))
        picks = 1<<(k*(r-1)+j)
        while col and col.bit_length() in pivots:
            a,b = pivots[col.bit_length()]
            col,picks = col^a,picks^b
        if col:
            pivots[col.bit_length()] = col,picks
    result = []
    for t in range(m):
        goal = 1<<(t*(r-1))
        picks = 0
        while goal:
            a,b = pivots[goal.bit_length()]
            goal,picks = goal^a,picks^b
        coeff = [(picks>>(k*(r-1))) & ((1<<(r-1))-1) for k in range(d)]
        # Same residues mod Phi_r, all zero at Y=1.
        result.append([a^(mask if a.bit_count()%2 else 0) for a in coeff])
    return result


def ordinary_add_pairs(seq):
    s=set()
    for x in seq:
        if x in s:
            s.remove(x)
        else:
            s.add(x)
    return s


def geometric(a,m):
    if m==0:
        return 0
    subtotal=geometric(field_mul(a,a,283),m//2)
    out=field_mul(1^a,subtotal,283)
    return out ^ (power(a,m-1,283) if m%2 else 0)


def xval(s,x):
    total=0
    for k in s:
        total ^= power(x,k,283)
    return total


def quotient(s,L,x):
    assert not ordinary_add_pairs(e%L for e in s)
    out=0
    z=power(x,L,283)
    for e in s:
        a,b = divmod(e,L)
        out ^= field_mul(power(x,b,283),geometric(z,a),283)
    return out


def check(n,clauses):
    ps=[]
    for p in primes():
        if p%8==7:
            ps.append(p)
            if len(ps)==n:
                break
    f,L,d,_=compile_cyclic(n,clauses)
    r=L//prod(ps)
    E={i*(L//r) for i in range(r)}
    flag=E^{0}
    ff=set(bits(f))
    b=[addexps((L//p)*a for a in {(u*u)%p for u in range(1,p)}) for p in ps]
    violations=[{i*(L//p) for i in range(p)} for p in ps]
    for row in clauses:
        v=1
        for lit in row:
            v=times(v,b[abs(lit)-1]^int(lit>0),L)
        violations.append(set(bits(v)))
    masks=projectors(r,len(violations))
    q=1<<d
    d_f=ff^{e*q for e in ff}
    d_ef=ordinary_add_pairs(a+c for a in E for c in ff^{0})
    cases=0
    for x in (0,1,2,7,11):
        F=xval(ff,x)
        H=1^power(F,q-1,283)
        B=1^power(x,L,283)
        Qf=quotient(d_f,L,x)
        Qe=field_mul(quotient(d_ef,L,x),geometric(F,q-1),283)
        quals=[]
        for v,coeff in zip(violations,masks):
            wt=ordinary_add_pairs(a+b for a in flag for b in v)
            coeffs=[{(L//r)*j for j in bits(a)} for a in coeff]
            ksum=0
            for k,cs in enumerate(coeffs):
                wt ^= ordinary_add_pairs(a+(b<<k) for a in cs for b in ff)
                ksum ^= field_mul(xval(cs,x),power(F,(1<<k)-1,283),283)
            val=field_mul(Qe,xval(v,x),283)^field_mul(H,quotient(wt,L,x),283)^field_mul(Qf,ksum,283)
            assert field_mul(B,val,283)==field_mul(H,xval(v,x),283)
            quals.append(val)
            cases+=1
        if (1,) in clauses and (-1,) in clauses:
            i,j=clauses.index((1,)),clauses.index((-1,))
            assert field_mul(B,quals[n+i]^quals[n+j],283)==H
    return cases


def main():
    count=0
    for n,rows in ((1,[(1,),(-1,)]),(1,[(1,1),(-1,)]),
                   (2,[(1,),(-1,),(1,2),(-1,-2)]),
                   (2,[(1,),(-1,),(2,-1,2)]),
                   (1,[(1,),(-1,),(1,),(-1,),(1,),(-1,),(1,),(-1,),(1,)])):
        count+=check(n,rows)
    for r in (7,17):
        proj=projectors(r,min(order(r),5))
        assert all(a.bit_count()%2==0 for co in proj for a in co)
    print(f"{count} ordinary quotient evaluations for extracted violation projectors, "
          "padded touching-clause unit proofs, two split tag algebras")


if __name__=='__main__':
    main()
