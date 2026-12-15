"""A one-query test with exactly matched moments on public slot addresses."""
from fractions import Fraction as Q
from itertools import product
from math import comb

from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    Certificate, Stage, choose, decode, public_rows, receive, slot
)


def cases(m):
    return tuple(1<<i for i in range(m))+((1<<m)-1,)


def fixture(m):
    # Each first position has the right color, so the output is OR.
    return Certificate((Stage(m,2,1,1,(0,)),),3,2,prefix=1)


def source(l,mask):
    """An intersection block with one varied occurrence.
    Other columns are inactive as intersections.
    """
    m=l.stages[0].groups
    a=sum(1<<(4*j) for j in range(m))
    return sum(1<<(4*j) for j in range(m) if mask>>j&1),a,a


def addresses(l,b):
    m=l.stages[0].groups
    tags = {}
    for c,(a,i,j) in l.banks.items():
        if (a,i,j%4)==(b,0,0):
            tags.setdefault(j//4,[]).append(l.n+slot(l.n,c))
    assert len(tags)==m and all(len(v)==2 for v in tags.values())
    # A public required clause supplies the constant phase (+1).
    return (l.n+slot(l.n,min(l.base)),)+tuple(min(tags[j]) for j in range(m))


def phases(l,b,trial):
    active = {j:w for j,w,_ in trial[l.mark:]}
    return tuple(1-2*active.get(t,1) for t in addresses(l,b))


def walsh(a):
    out = list(a)
    n = len(out)
    assert n&(n-1)==0
    s = 1
    while s<n:
        for j in range(0,n,2*s):
            for r in range(j,j+s):
                out[r],out[r+s] = out[r]+out[r+s],out[r]-out[r+s]
        s *= 2
    assert sum(v*v for v in out)==n*n
    return tuple(out)


def matched(m):
    c=(m+1)//2
    assert 2*c==m+1
    w=Q(m,c**2)
    for j in (1,2):
        target=Q(comb(c,j),comb(m,j))*w
        assert Q(m*comb(1,j)+comb(m,j),(m+1)*comb(m,j))==target
    return w


def early(l,x,y):
    rows=(source(l,x),source(l,y))
    p=public_rows(l,rows,(1,))
    assert decode(l,p,(1,))==rows
    d=[]
    for b,r in enumerate((x,y)):
        z=phases(l,b,p[b])
        assert z==phases(l,b,p[1-b])
        assert z[0]==1
        assert sum((v<0)<<j for j,v in enumerate(z[1:]))==r
        amplitudes=walsh(z)
        d.append(1-Q(amplitudes[0]**2,len(z)**2))
    return tuple(d)


def mixtures(l,x,y):
    """A bounded one-query policy, with ordinary scan only on continuation."""
    m=l.stages[0].groups
    cutoff=Q(2,3)/(1-matched(m))
    p,r=early(l,x,y)
    return (p+(1-r)*cutoff)/2,(r+(1-p)*cutoff)/2


def beams():
    """Three genuine owner bits per arm from one joint bottom entry.
    The first address polynomial is constant. The others may use both arms.
    Measurement 0 stops. Measurements 1..3 open fresh lists at 1,2,3 bits.
    Addresses in the second list are local to the measurement label.
    """
    X=tuple(1<<(1<<i) for i in range(6))
    def q(i,j):
        return 0 if i==j==0 else (1<<((1<<i)|(1<<j)))
    first=(0,q(0,1),q(5,4)^X[0],q(1,4)^q(2,3))
    second={
        1:(X[2],q(1,2)^q(5,0)),
        2:(0,q(2,4),X[2]^q(1,5),X[4]^q(2,1)),
        3:tuple(q(i%6,(i+1)%6)^X[(i*3+1)%6] for i in range(8)),
    }
    return first,second


def signs(q,x):
    """XOR of products of the bits in x, monomial sets encoded as masks."""
    v=1
    while q:
        m=(q&-q).bit_length()-1
        if x&m==m:
            v=-v
        q&=q-1
    return v


def counted_paths():
    """Expand all bra and ket pairs. q encodes an entire GF(2) polynomial."""
    first,second=beams()
    probes=(first,*second.values())
    assert all(m.bit_count()<=2 for xs in probes for q in xs
               for m in range(64) if q>>m&1)
    rows = []
    for label in range(4):
        after=second.get(label,(0,))
        for out in range(len(after)):
            amp=[]
            for i,a in enumerate(first):
                for j,b in enumerate(after):
                    phase=(-1)**((i&label).bit_count()+(j&out).bit_count())
                    amp.append((a^b,Q(phase,len(first)*len(after))))
            # For each measured branch retain absolute mass before cancellation.
            pairs={}
            for a,u in amp:
                for b,v in amp:
                    pairs[a^b]=pairs.get(a^b,0)+u*v
            assert sum(abs(u) for a,u in amp)**2==1
            cost=2+(0 if not label else label)
            rows.append((label,out,cost,pairs))
    return rows


def expansion(l,x,y,table):
    """Read the actual six first private entries with all other inputs fixed."""
    p=public_rows(l,((x&1,x>>1&1,x>>2&1),(y&1,y>>1&1,y>>2&1)),(1,))
    flags={i:a for i,a,b in p[0][l.mark:]}
    cells={tag:flags.get(l.n+slot(l.n,c),1) for c,tag in l.banks.items()}
    assert all(cells[b,i,0]==(z>>i)&1 for b,z in enumerate((x,y)) for i in range(3))
    z=sum(cells[b,i,0]<<(3*b+i) for b,i in product((0,1),range(3)))
    first,second=beams()
    raw=walsh([signs(q,z) for q in first])
    prob=[]
    for label,out,cost,pairs in table:
        after=second.get(label,(0,))
        scores=walsh([signs(q,z) for q in after])
        value=Q(raw[label]*scores[out],len(after)*4)**2
        assert value==sum(v*signs(q,z) for q,v in pairs.items())
        prob.append(value)
    assert sum(prob)==1
    return tuple(prob)
