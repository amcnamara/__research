"""Translated crosses. No center or word is supplied to the signed reader."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import product

from a_linear_union_of_signed_product_hashes import Combined,scale
from choosing_a_hash_for_signed_three_way_choices import cube
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows
from one_activation_body_for_all_hashes_and_parity_masks import bits,parity
from one_signed_body_for_two_projection_widths import eliminate,unpack
from passive_histories_on_a_public_noise_verifier import read_source


def source(f,k,signs,b,t):
    """For every pair of indices require binary-coordinate match OR trit match."""
    if not (f and k and 0<=signs<1<<(3*k) and 0<=b<1<<f and
            len(t)==k and all(i in range(3) for i in t)):
        raise ValueError("bad cross")
    c=cube(k,signs)
    for i,j in product(range(f),range(k)):
        a=3*k+i+1
        v=3*j+t[j]+1
        extra=3*j+(t[j]+1)%3+1
        bit=a if b>>i&1 else -a
        letter=-v if signs>>(v-1)&1 else v
        for e in (extra,-extra):
            c.append(tuple(sorted((bit,letter,e),key=abs)))
    return sorted(c)


def pattern(n,rows):
    """Read both strings by their polarities, then check the whole template."""
    on=defaultdict(set)
    for row in rows:
        key=tuple(abs(a) for a in row)
        on[key].add(sum(1<<i for i,a in enumerate(row) if a<0))
    k=0
    s=0
    while True:
        key=tuple(3*k+i+1 for i in range(3))
        mask=[q for q in range(8) if on[key]=={q^v for v in (0,3,5,6,7)}]
        if len(mask)!=1:
            break
        s |= mask[0]<<(3*k)
        k+=1
    f=n-3*k
    if not k or not f:
        raise ValueError("missing arm")
    bits_seen=[set() for _ in range(f)]
    letters=[set() for _ in range(k)]
    for key,bad in on.items():
        if not bad or key[-1]<=3*k:
            continue
        if key[1]>3*k or len(bad)!=2:
            raise ValueError("unknown cross clauses")
        i=key[2]-3*k-1
        for w in bad:
            bits_seen[i].add(1-(w>>2))
        a,b=sorted(bad)
        if a^b not in (1,2):
            raise ValueError("bad padding")
        at=key[1 if a^b==1 else 0]-1
        letters[at//3].add(at%3)
    if any(len(x)!=1 for x in bits_seen+letters):
        raise ValueError("ambiguous cross")
    b=sum(next(iter(x))<<i for i,x in enumerate(bits_seen))
    t=tuple(next(iter(x)) for x in letters)
    if sorted(rows)!=source(f,k,s,b,t):
        raise ValueError("not a cross")
    return f,k,s,b,t


def center(f,k,signs,b,t):
    return signs^(b<<(3*k))^sum(1<<(3*j+a) for j,a in enumerate(t))


def accept(word,rows,p):
    return all((r[0]+sum(a*z for a,z in zip(r[1:],word,strict=True)))%p==0 for r in rows)


def read(n,trials):
    """Return the direct old center and a feasible marked answer or None."""
    template=Combined(n,[])
    rows=sorted(read_source(template,trials[0]))
    f,k,s,b,t=pattern(n,rows)
    p=Combined(n,rows)
    h=tuple(a-1 for _,a,_ in trials[0][:p.prefix])
    if trials!=public_rows(p,None,h):
        raise ValueError("wrong print")
    c=center(f,k,s,b,t)
    assert p.verified(c)
    data=p.parse(h)
    if data is None:
        return c,None
    R,B,T=data
    fixed=bits(b,f)
    for j in range(p.J+1):
        binary,tern=B[:max(0,R-scale(j))],T[:j]
        u,v=None,None
        if accept(t,tern,3):
            u=eliminate(binary,f,2)
            v=t
        if u is None and accept(fixed,binary,2):
            u=fixed
            v=eliminate(tern,k,3)
        if u is not None and v is not None:
            x=unpack(p.B,p.T,u,v)
            assert p.verified(x)
            mask=sum(z<<i for i,z in enumerate(h[p.start:-1]))
            return c,(x,h[-1]^parity(mask&p.field.tag(x,p.t)))
    return c,None


def heights(p,m):
    """Number of evaluation lists with first nonzero just after h."""
    return [(p-1)*p**(m-1-h) for h in range(m)]+[1]


def arm(p,d,m):
    """Counts at all prefix lengths. Two tables per length: RHS nonzero, zero."""
    ranks=Counter({0:1})
    table=[]
    for l in range(m+1):
        table.append((Counter(),Counter()))
        nxt=Counter()
        for r,c in ranks.items():
            nxt[r]+=c*p**r
            nxt[r+1]+=c*(p**d-p**r)
            if c==0:
                continue
            size=p**(d-r)
            mult=p**((m-l)*d)
            table[l][1][size]+=c*mult
            if l:
                numer=c*(p**r-1)
                assert numer%(p**l-1)==0
                good=numer//(p**l-1)
                table[l][0][size]+=good*mult
                table[l][0][0]+=(c-good)*mult
        ranks=+nxt
        assert sum(table[l][1].values())==p**(d*m)
        assert not l or sum(table[l][0].values())==p**(d*m)
    table.append((Counter({0:p**(d*m)}),Counter()))
    return table


def census(f,k):
    """Exact histograms (center survives, count) conditional on valid trits."""
    n=f+3*k
    q=1<<(2*n+4).bit_length()
    J=k+1
    A=arm(2,f,q-1)
    B=arm(3,k,J)
    cuts=[next((j for j in range(J+1) if scale(j)>=t),J+1) for t in range(q)]
    hist=Counter()
    events=Counter()
    for h,ch in enumerate(heights(2,q-1)):
        for l,cl in enumerate(heights(3,J)):
            for R in range(q):
                i=max(0,R-scale(l))
                j=cuts[max(0,R-h)]
                hit=h>=i
                assert hit==(l>=j)
                events[hit,i,j]+=ch*cl
    for (hit,i,j),mass in events.items():
        for a,m in A[i][hit].items():
            for b,t in B[j][hit].items():
                hist[hit,a+b-hit]+=mass*m*t
    assert sum(hist.values())==q*2**((q-1)*(1+f))*3**(J*(1+k))
    return +hist


def rates(f,k,hist):
    """With more than 2t words bound their force by 2^(1-2t) from above."""
    n=f+3*k
    d=2*max(3,n.bit_length()**2-1)
    den=sum(hist.values())<<(d-1)
    def counts(need):
        total=upper=0
        for (hit,s),mass in hist.items():
            if not s or need and not hit:
                continue
            if s<=d:
                total+=mass<<(d-s)
            else:
                upper+=mass
        return total,total+upper
    a,b=counts(False)
    c,e=counts(True)
    return (Fraction(a,den),Fraction(b,den)),(Fraction(c,b),Fraction(e,a))
