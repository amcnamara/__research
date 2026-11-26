"""Check all symbolic bins, proof substitutions and actual field cubes on compiled masks."""
from itertools import product
from math import gcd
from random import Random


def add(a,b,i=1,j=1):
    return tuple(i*x+j*y for x,y in zip(a,b))


def atom_table(n,gates):
    nvars=n+len(gates)
    basis=[tuple(int(i==j) for i in range(nvars)) for j in range(nvars)]
    tags=[]
    marks=[]
    for z,(i,j,bit) in enumerate(gates,n):
        tags.append(add(basis[i],basis[j],2,1))
        marks.append(add(tags[-1],basis[z],1,-2))
        assert (bit==1)==(i==j)
    assert len(set(tags))==len(tags)
    return basis+marks,tags


def pack(n,gates):
    nodes,tags=atom_table(n,gates)
    nvars=n+len(gates)
    keys={}
    for a,v in enumerate(nodes):
        for b,w in enumerate(nodes):keys.setdefault(add(v,w,2,1),[]).append((a,b))
    assert {e for e,pairs in keys.items() if len(pairs)>1}==set(tags)
    for z,(i,j,_) in enumerate(gates,n):
        assert set(keys[tags[z-n]])=={(i,j),(z,nvars+z-n)}
    # Differences between all pair keys include all atom-position differences.
    forbidden=[set() for _ in range(nvars)]
    names=list(keys)
    for t,e in enumerate(names):
        for f in names[:t]:
            v=add(e,f,1,-1)
            last=max(i for i,c in enumerate(v) if c)
            an=gcd(*v)
            norm=tuple(c//(an if v[last]>0 else -an) for c in v[:last+1])
            forbidden[last].add(norm)
    pos=[]
    for rows in forbidden:
        avoid=set()
        for row in rows:
            a=-sum(x*c for x,c in zip(pos,row))
            if a%row[-1]==0:avoid.add(a//row[-1])
        x=1
        while x in avoid:x+=1
        pos.append(x)
    D=2*max(pos)+1
    pos=[x+D for x in pos]
    ev=lambda v:sum(a*x for a,x in zip(v,pos))
    K={ev(k):v for k,v in keys.items()}
    assert len(K)==len(keys) and min(ev(v) for v in nodes)>=0
    h=3
    while h<=max(K):h*=7
    return [ev(v) for v in nodes],[ev(t) for t in tags],K,h


def integer_poly_mul(a,b):
    total=0
    while b:
        bit=b&-b
        total^=a<<(bit.bit_length()-1)
        b^=bit
    return total


def mod(a,f):
    while a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
    return a


def poly_gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a


def field_cube(a,h):
    f=(1<<h)|(1<<(h//3))|1
    sq=mod(integer_poly_mul(a,a),f)
    return mod(integer_poly_mul(sq,a),f)


def test_field(h):
    f=(1<<h)|(1<<(h//3))|1
    # Rabin's irreducibility criterion using every prime divisor of h.
    u=2
    for j in range(1,h+1):
        u=mod(integer_poly_mul(u,u),f)
        if j in {h//p for p in (3,7) if h%p==0}:assert poly_gcd(f,u^2)==1
    assert u==2


def check_compiler(n,gates):
    pos,tags,keys,h=pack(n,gates)
    m=n+len(gates)
    tested=0
    for bits in product(range(2),repeat=m):
        vals=list(bits)+[1]*len(gates)
        x=sum(v<<j for v,j in zip(vals,pos))
        y=field_cube(x,h)
        reconstructed=0
        good=[]
        residuals=[]
        for j,terms in keys.items():
            items=[vals[v]*vals[w] for v,w in terms]
            value=sum(items)%2
            reconstructed|=value<<j
            if len(terms)==1:assert ((y>>j)&1)==items[0]
            else:
                g=tags.index(j);i,k,bit=gates[g]
                assert value==bits[n+g]^(bits[i]*bits[k])
                good.append(value==bit)
            # The projected raw prefix map is monomial until the second live term,
            # then the source gate's required constant even on an invalid source word.
            current=0
            for t,v in enumerate(items):
                assigned=gates[tags.index(j)][2] if len(items)==2 and t==1 else current^v
                if assigned!=(current^v):residuals.append(j)
                current=assigned
        assert y==reconstructed
        assert all(good)==all(bits[n+t]==(bits[i]*bits[j]^bit)
                              for t,(i,j,bit) in enumerate(gates))
        assert set(residuals)=={tags[t] for t,(i,j,bit) in enumerate(gates)
                                if bits[n+t]!=(bits[i]*bits[j]^bit)}
        tested+=1
    return h,tested


def raw_cube(h,x):
    """Independent canonical ANF, including field reduction on unrestricted x."""
    y=0
    f=(1<<h)|(1<<(h//3))|1
    for i in range(h):
        if not x>>i&1:continue
        y^=mod(1<<(3*i),f)
        for j in range(i):
            if x>>j&1:y^=mod((1<<(2*i+j))^(1<<(2*j+i)),f)
    return y


def inverse_checks():
    rng=Random(637)
    degrees=[]
    for h in (3,21):
        modulus=(1<<h)|(1<<(h//3))|1
        def mul(a,b):return mod(integer_poly_mul(a,b),modulus)
        def evaluate(coef,x):
            value=0
            for a in coef:
                value^=mul(a,x)
                x=mul(x,x)
            return value
        def inv(a):
            assert a
            # a^(2^h-2) as the product of Frobenius conjugates excluding a.
            z=1
            for _ in range(h-1):
                a=mul(a,a)
                z=mul(z,a)
            return z
        for _ in range(48):
            inp=rng.sample(range(h),rng.randrange(1,min(5,h)+1))
            out=rng.sample(range(h),rng.randrange(min(4,h)+1))
            x0=rng.randrange(1<<h)
            y0=rng.randrange(1<<h)
            coef=[1]
            for i in out:
                w=evaluate(coef,1<<i)
                coef=[mul(a,w)^b for a,b in zip(coef+[0],[0]+[mul(a,a) for a in coef])]
            values=[]
            for bits in range(1<<len(inp)):
                x=x0^sum((1<<i) for j,i in enumerate(inp) if bits>>j&1)
                y=field_cube(x,h)
                H=evaluate(coef,y^y0)
                assert (H==0)==((y^y0)&~sum(1<<i for i in out)==0)
                if H:
                    R=inv(H)
                    assert mul(H,R)==1
                    values.append(R)
            if len(values)!=(1<<len(inp)):continue
            for j in range(len(inp)):
                for mask in range(len(values)):
                    if mask>>j&1:values[mask]^=values[mask^(1<<j)]
            degrees.append((len(inp),max(i.bit_count() for i,v in enumerate(values) if v)))
    assert degrees
    return len(degrees),max(d for _,d in degrees),sum(k==d for k,d in degrees)


if __name__=='__main__':
    for h in (3,21,147):test_field(h)
    rng=Random(2043)
    for h in (3,21):
        for _ in range(40):
            x=rng.randrange(1<<h)
            assert raw_cube(h,x)==field_cube(x,h)
    circuits=[
        (1,[(0,0,1)]),
        (2,[(0,1,0),(2,2,1)]),
        (2,[(0,0,1),(1,2,0),(0,3,0)]),
        (3,[(0,1,0),(0,2,0),(3,4,0),(5,5,1)]),
        (3,[(0,0,1),(1,1,1),(3,4,0),(2,5,0)]),
        (2,[(0,0,1),(1,2,0),(0,3,0),(1,4,0),(5,5,1)]),
    ]
    checks=[check_compiler(n,g) for n,g in circuits]
    print('compiled fields and full input words',checks,'total',sum(c for _,c in checks))
    print('irreducible odd trinomials through degree 147; 80 unrestricted raw ANFs')
    print('negative inverse tables, largest degree, full-degree examples',inverse_checks())
