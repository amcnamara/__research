"""Compare the normal-satellite shortcuts with expanded small linear systems."""
from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd, prod

from cyclic_positive_braid_spheres import exact_determinant


def matrix_product(a,b,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]


def determinant_mod(a,p):
    a=[row.copy() for row in a]
    value=1
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]%p),None)
        if i is None:
            return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            value=-value
        value=value*a[j][j]%p
        inv=pow(a[j][j],-1,p)
        for row in a[j+1:]:
            scale=row[j]*inv%p
            for k in range(j,len(a)):
                row[k]=(row[k]-scale*a[j][k])%p
    return value


def laminar_trial(n,weights,curves):
    # Round contiguous twist intervals act on each enclosed free generator by
    # conjugating with the ordered product inside the interval raised to k.
    p=421
    z0=next(v for v in range(2,p) if pow(v,n,p)==1 and
            all(pow(v,d,p)!=1 for d in range(1,n) if n%d==0))
    size=len(weights)
    identity=[[int(i==j) for j in range(size)] for i in range(size)]
    tests=0
    for char in range(1,n):
        z=pow(z0,char,p)
        w=[pow(z,k,p) for k in weights]
        matrix=identity
        for lo,hi,k in curves:
            inside=prod(w[lo:hi])%p
            factor=pow(inside,k,p)
            geometric=k%p if inside==1 else (factor-1)*pow(inside-1,-1,p)%p
            twist=[row.copy() for row in identity]
            prefix=1
            for i in range(lo,hi):
                for j in range(lo,hi):
                    twist[i][j]=(int(i==j)*factor+geometric*prefix*(1-w[j]))%p
                prefix=prefix*w[i]%p
            matrix=matrix_product(matrix,twist,p)
        for x in (2,3,11):
            raw=determinant_mod([[int(i==j)-x*v for j,v in enumerate(row)]
                                 for i,row in enumerate(matrix)],p)
            expected=1-x
            for lo,hi,k in curves:
                proper=[(a,b) for a,b,_ in curves if lo<=a and b<=hi and
                        (a,b)!=(lo,hi)]
                children=[(a,b) for a,b in proper if not any(
                    (c,d)!=(a,b) and c<=a and b<=d for c,d in proper)]
                count=hi-lo-sum(b-a-1 for a,b in children)
                shift=sum(m*sum(weights[a:b]) for a,b,m in curves if a<=lo and hi<=b)
                expected=expected*pow(1-x*pow(z,shift,p),count-1,p)%p
            assert raw==expected%p, (n,weights,z,curves,x,raw,expected)
            tests+=1
    return tests


def poly_mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return trim(out)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(a,b):
    a=list(map(Fraction,a))
    quotient=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        d=len(a)-len(b)
        c=a[-1]/b[-1]
        quotient[d]=c
        for i,v in enumerate(b):
            a[d+i]-=c*v
        trim(a)
    return trim(quotient),a


def poly_gcd(a,b):
    while b:
        a,b=b,divide(a,b)[1]
    return [x/Fraction(a[-1]) for x in a] if a else []


def resultant_nonidentity(poly,n):
    base=[1]*n
    cols=[divide([0]*j+poly,base)[1] for j in range(n-1)]
    matrix=[[int(col[i]) if i<len(col) else 0 for col in cols] for i in range(n-1)]
    return abs(exact_determinant(matrix))


def phi_poly(m):
    p=[-1]+[0]*(m-1)+[1]
    for d in range(1,m):
        if m%d==0:
            p,rem=divide(p,phi_poly(d))
            assert not rem
    return list(map(int,p))


def mobius(n):
    if n==1:
        return 1
    return -sum(mobius(d) for d in range(1,n) if n%d==0)


def check_resultants():
    total=0
    for n,m,a in product((3,5,7,9,15),(1,2,3,4,6,10,12),(1,2,3,5,6)):
        orig=phi_poly(m)
        expanded=[0]*(a*(len(orig)-1)+1)
        expanded[::a]=orig
        actual=resultant_nonidentity(expanded,n)
        E=0
        v=Fraction(1)
        for d in range(1,m+1):
            if m%d==0 and (e:=mobius(m//d)):
                step=a*d
                g=gcd(n,step)
                E+=e*(g-1)
                v*=Fraction(step**(g-1)*(n//g)**g)**e
        assert actual==(0 if E else v)
        total+=1
    return total


def product_sparse(f,g):
    result={}
    for (a,b),c in f.items():
        for (j,k),d in g.items():
            key=(a+j,b+k)
            result[key]=result.get(key,0)+c*d
    return {j:x for j,x in result.items() if x}


def along(f,v):
    # Canonical cosets modulo each primitive direction with first positive pivot.
    h=next(i for i in range(2) if v[i])
    fibers={}
    for point,c in f.items():
        t=point[h]//v[h]
        base=tuple(x-t*y for x,y in zip(point,v))
        fibers.setdefault(base,{})[t]=c
    polys={}
    for base,coef in fibers.items():
        low=min(coef)
        p=[coef.get(i,0) for i in range(low,max(coef)+1)]
        polys[base]=(low,p)
    factor=reduce(poly_gcd,(p for _,p in polys.values()))
    # Each coset polynomial has nonzero constant term, so no Laurent unit is selected.
    if len(factor)==1:
        return f,[1]
    rem={}
    for base,(low,p) in polys.items():
        q,rest=divide(p,factor)
        assert not rest
        for i,x in enumerate(q):
            if x:
                key=tuple(a+(low+i)*b for a,b in zip(base,v))
                rem[key]=x
    return rem,factor


def check_direction_factors():
    trials=0
    families=[((1,0),[1,1,2]),((0,1),[-2,0,1,1]),((1,-1),[3,0,1]),
              ((2,1),[2,-1])]
    genuine={(0,0):1,(1,0):1,(0,1):1}
    for mask,extra in product(range(16),(False,True)):
        original=genuine if extra else {(0,0):1}
        factors=[]
        for j,(v,p) in enumerate(families):
            if mask>>j&1:
                g={tuple(i*k for k in v):c for i,c in enumerate(p) if c}
                original=product_sparse(original,g)
                factors.append((v,len(p)-1))
        residual=original
        got=[]
        for v,_ in families:
            residual,p=along(residual,v)
            if len(p)>1:
                got.append((v,len(p)-1))
        assert got==factors
        assert len(residual)==(3 if extra else 1)
        trials+=1
    return trials


def mod_div(a,b,p):
    a=[v%p for v in a]
    trim(a)
    q=[0]*max(0,len(a)-len(b)+1)
    inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        d=len(a)-len(b)
        c=a[-1]*inv%p
        q[d]=c
        for i,x in enumerate(b):
            a[d+i]=(a[d+i]-c*x)%p
        trim(a)
    return trim(q),a


def mod_gcd(a,b,p):
    a=trim([v%p for v in a])
    b=trim([v%p for v in b])
    while b:
        a,b=b,mod_div(a,b,p)[1]
    if a:
        inv=pow(a[-1],-1,p)
        a=[v*inv%p for v in a]
    return a


def sub(a,b):
    return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])


def matrix_rank_3_by_2(a,p):
    if any((a[i][0]*a[j][1]-a[j][0]*a[i][1])%p
           for i,j in ((0,1),(0,2),(1,2))):
        return 2
    return int(any(v%p for row in a for v in row))


def check_bands():
    p=421
    trials=0
    for n,d in ((15,3),(21,3),(21,7),(35,5),(105,7)):
        q=n//d
        roots=[x for x in range(1,p) if pow(x,n,p)==1]
        tags={pow(x,q,p) for x in roots}
        for case in range(5):
            # A row entry is a sum of k*Y^i*U^j. Some entire tags lose rank.
            if case==0:
                z=[(1,0,0),(-1,0,1)]
                entries=[[z,[]],[[],[(1,0,0)]],[[],[]]]
            elif case==1:
                z=[(1,0,0),(-1,1,1)]
                entries=[[z,[]],[[],z],[[],[]]]
            else:
                entries=[[[((i+2*j+case)%5-2,(j+i)%3,(case+i)%3),
                           (1,(i*j+case)%4,j)] for j in range(2)] for i in range(3)]
            for tag in tags:
                def specialize(terms):
                    a=[0]*(1+max((i for _,i,_ in terms),default=0))
                    for c,i,j in terms:
                        a[i]=(a[i]+c*pow(tag,j,p))%p
                    return trim(a)
                mat=[[specialize(e) for e in row] for row in entries]
                first=reduce(lambda a,b:mod_gcd(a,b,p), (e for row in mat for e in row),[])
                minors=[sub(poly_mul(mat[i][0],mat[j][1]),poly_mul(mat[i][1],mat[j][0]))
                        for i,j in ((0,1),(0,2),(1,2))]
                second=reduce(lambda a,b:mod_gcd(a,b,p),minors,[])
                smith=[first] if first else []
                if second:
                    part,rem=mod_div(second,first,p)
                    assert not rem
                    smith.append(part)
                eq=[-tag]+[0]*(q-1)+[1]
                predicted=sum(q-(len(mod_gcd(v,eq,p))-1) for v in smith)
                raw=0
                for x in roots:
                    if pow(x,q,p)==tag:
                        evaluated=[[sum(c*pow(x,i+q*j,p) for c,i,j in e)%p for e in r]
                                   for r in entries]
                        raw+=matrix_rank_3_by_2(evaluated,p)
                assert raw==predicted
                trials+=1
    return trials


if __name__=="__main__":
    laminar=0
    for n in (3,5,7,15,21):
        for w in ([1,1,1,1,1], [1,n-1,1,1,n-1], [2,1,2,1,2]):
            if gcd(n,sum(w))!=1:
                continue
            for root,inner in ((1,-1),(2,3),(-1,1),(0,2)):
                laminar+=laminar_trial(n,w,[(0,5,root),(0,3,inner),(0,2,2),(3,5,-2)])
    print(f"{laminar} laminar Fox characteristic tests, {check_resultants()} "
          f"cyclotomic-resultant values, {check_direction_factors()} direction extractions, "
          f"{check_bands()} tagwise Smith rank sums")
