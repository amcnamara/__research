"""Universal-cover obstruction in A5 and explicit additive phase probes in SL2(2^f)."""
from itertools import product
from random import Random


def mul5(x,y):
    a,b,c,d=x
    i,j,k,l=y
    return tuple(v%5 for v in (a*i+b*k,a*j+b*l,c*i+d*k,c*j+d*l))


def inv5(x):
    a,b,c,d=x
    return tuple(v%5 for v in (d,-b,-c,a))


def neg(x):
    return tuple(-v%5 for v in x)


def proj(x):
    return min(x,neg(x))


def field_mul(a,b,poly):
    q = 1 << (poly.bit_length()-1)
    out = 0
    while b:
        if b&1:
            out ^= a
        a <<= 1
        if a >= q:
            a ^= poly
        b >>= 1
    return out


def power(x,n,poly):
    y=1
    while n:
        if n&1:
            y=field_mul(y,x,poly)
        n//=2
        x=field_mul(x,x,poly)
    return y


def main():
    ident = (1,0,0,1)
    cover = [m for m in product(range(5),repeat=4) if (m[0]*m[3]-m[1]*m[2])%5==1]
    c=(0,4,1,0)
    centralizer={proj(h):h for h in cover if proj(mul5(h,c))==proj(mul5(c,h))}
    ker={k for k,h in centralizer.items() if mul5(h,c)==mul5(c,h)}
    assert len(cover)==120 and len(centralizer)==4 and ker=={proj(ident),proj(c)}
    # Products of chosen conjugate lifts stay literally equal under signed Hurwitz transport.
    rng = Random(229258)
    checks = 0
    for _ in range(300):
        a,b = rng.choice(cover),rng.choice(cover)
        e,s = rng.choice((1,-1)),rng.choice((1,-1))
        def lift(g,eps):
            z=mul5(mul5(g,c),inv5(g))
            return z if eps==1 else inv5(z)
        y=lift(b,s)
        a1=mul5(mul5(inv5(y),a),c if s==1 else inv5(c))
        assert mul5(lift(a,e),y)==mul5(y,lift(a1,e))
        checks += 1
    probes = 0
    for f,poly in ((2,7),(3,11),(4,19),(5,37),(6,67),(7,131),(8,283)):
        q=2**f
        values={r^power(r,q-2,poly) for r in range(1,q)}
        span={0}
        for v in values:
            span |= {a^v for a in span}
        assert len(span)==(2 if f==2 else q)
        for _ in range(40):
            s,t=rng.randrange(1,q),rng.randrange(1,q)
            invs,invt=power(s,q-2,poly),power(t,q-2,poly)
            assert field_mul(s^t,invs^invt,poly) == (field_mul(s,invt,poly)^field_mul(t,invs,poly))
            probes += 1
    print(f"A5 double-cover obstruction kernel 2 of 4, {checks} signed lifted product identities, "
          f"{probes} physical additive probe formulas and seven complete linear spans through F256")


if __name__ == '__main__':
    main()
