"""Public re-encoding of proper 3-SAT with prescribable pairs.

One slot per wire. Slot labels are stable across rows, unlike compact CNF
numbers. Only partial accumulations can be missing at some seeds. The
constant is the low bit of a measurement; sites are 1-based in the CNF.
"""
from itertools import combinations,product

from choosing_one_masked_site_on_the_genuine_power_address import (
    bit, parity, valid, value,
)


def parameters(n,m):
    first=4*n+m
    auxiliary=first+5
    return first,auxiliary,first+auxiliary


def rows(n,m,rng):
    return tuple(rng.getrandbits(n+1) for _ in range(parameters(n,m)[2]))


def indices(u):
    while u:
        a=u&-u
        yield a.bit_length()-1
        u^=a


def pads(n,m,i):
    first,k,_=parameters(n,m)
    a,b=(i,i+2) if i<first else (i-first+1,i-first+2)
    return first+a%k,first+b%k


def preview(n,m):
    """All possible slots. Only the ordinal prefix slots may be absent."""
    L=parameters(n,m)[2]
    yield from range(L)
    for j in range(n):
        yield from (("share",b,j) for b in range(2))
        yield from (("tie",j,h) for h in range(3))
    for i in range(m):
        for j in range(3):
            yield from (("link",i,j,h) for h in range(2))
            yield ("lit",i,j)
            yield ("or",i,j)
    for i in range(L):
        yield ("pad",i)
        yield ("end",i)
        for j in range(1,3*n):
            yield ("part",i,j)


def prefix(slot):
    return type(slot) is tuple and slot[0]=="part"


class Print:
    def __init__(self,n,F,R):
        self.n,self.F,self.R=n,F,R
        m=len(F)
        self.start,k,L=parameters(n,m)
        assert n>=3 and L==len(R) and all(0<=q<2<<n for q in R)
        self.id={}
        self.form={}
        self.clauses=[]

        def site(slot,mask,extra=0,old=()):
            assert slot not in self.id
            i=len(self.id)+1
            self.id[slot]=i
            self.form[slot]=(mask,extra,old)
            return i

        def add(*clause):
            assert len(clause)==len(set(map(abs,clause)))==3
            self.clauses.append(clause)

        def xor(a,b,z):
            for u,v in product((1,-1),repeat=2):
                add(u*a,v*b,-u*v*z)

        def nae(a,b,c):
            add(a,b,c)
            add(-a,-b,-c)

        def row(j):
            return self.id[j]

        for i in range(L):
            site(i,1<<i)
        for j in range(n):
            shares=[]
            for b in range(2):
                p=2*(b*n+j)
                shares.append(site(("share",b,j),3<<p,2<<j))
            a=2*j
            b=2*(n+j)
            joint=(1<<a)|(1<<b)
            u=site(("tie",j,0),joint)
            v=site(("tie",j,1),joint<<1)
            w=site(("tie",j,2),joint*3)
            xor(row(a),row(b),u)
            xor(row(a+1),row(b+1),v)
            xor(u,v,w)
            xor(*shares,w)

        for i,C in enumerate(F):
            assert len(C)==len(set(map(abs,C)))==3 and all(1<=abs(t)<=n for t in C)
            g=4*n+i
            a=[]
            for j,t in enumerate(C):
                p=2*(abs(t)-1)
                u=site(("link",i,j,0),(1<<g)|(1<<p))
                v=site(("link",i,j,1),(1<<g)|(3<<p))
                w=site(("lit",i,j),1<<g,old=(t,))
                xor(row(g),row(p),u)
                xor(u,row(p+1),v)
                xor(v,self.id["share",0,abs(t)-1],w if t>0 else -w)
                a.append(w)
            ors=[]
            for j in range(3):
                h=(j+1)%3
                w=site(("or",i,j),1<<g,old=(C[j],C[h]))
                ors.append(w)
                for u,v in combinations((a[j],a[h],-row(g)),2):
                    add(-u,-v,w)
                    add(u,v,-w)
                nae(w,a[(j+2)%3],row(g))
            for u,v in combinations(ors,2):
                nae(u,v,row(g))

        for i,q in enumerate(R):
            a,b=pads(n,m,i)
            mask=(1<<a)|(1<<b)
            current=pad=site(("pad",i),mask)
            end=site(("end",i),mask|(1<<i))
            xor(row(a),row(b),pad)
            xor(pad,row(i),end)
            bank=int(i<2*n)
            active=tuple(indices(q>>1))
            if not active:
                # Assert pad+end=q_0. Two polarities of a distinct padding wire.
                for sign in (-1,1):
                    for filler in (row(a),-row(a)):
                        add(sign*pad,(sign if q&1 else -sign)*end,filler)
                continue
            extra=0
            for j,x in enumerate(active*3,1):
                layer=(j-1)//len(active)
                t=2*(bank*n+x)
                wire=t+layer if layer<2 else ("share",bank,x)
                if j==3*len(active):
                    xor(current,self.id[wire],-end if q&1 else end)
                else:
                    d,e,_=self.form[wire]
                    mask^=d
                    extra^=e
                    out=site(("part",i,j),mask,extra)
                    xor(current,self.id[wire],out)
                    current=out

        self.N=len(self.id)

    def effective(self,slot):
        mask,extra,_=self.form[slot]
        for j in indices(mask):
            extra^=self.R[j]
        return extra

    def word(self,x):
        # Test and lift only. Neither x nor the output is given to the chooser.
        w=0
        for slot,i in self.id.items():
            old=self.form[slot][2]
            c=int(any(bit(x,j) for j in old))
            w|=(value(self.effective(slot),x)^c)<<(i-1)
        return w

    def pivot(self,slots):
        assert 1<=len(slots)<=2 and len(set(slots))==len(slots)
        mask=0
        for u in slots:
            mask^=self.form[u][0]
        parts={u[1] for u in slots if prefix(u)}
        if not mask:
            # Exactly the seven-wire same-clause exception, always a clique.
            return None
        aux=(mask>>self.start)<<self.start
        for j in indices(aux):
            if j not in parts:
                return j
        assert len(parts)<=1
        for j in indices(mask):
            if j not in parts:
                return j
        raise AssertionError("no free coefficient")

    def impose(self,slots,q):
        """Bijection: keep all but one original row; supply its replacement by q."""
        if not all(s in self.id for s in slots):
            return None
        p=self.pivot(slots)
        if p is None:
            return None
        R=list(self.R)
        R[p]^=q
        for s in slots:
            R[p]^=self.effective(s)
        return tuple(R)


def signed_score(n,F,R,slots,kind,q,z,chooser):
    """Score for the guessed output pair and one of its three Fourier terms.

    chooser receives the reprint and its public construction data. A clauses-only
    chooser can use G.N and G.clauses. It may decline or return (i,j,a,b) with
    i<j non-co-clausal and a,b in {0,1}.
    Call the oracle at most once. Pair order here follows stable slot labels,
    independent of the compact numbering (which can change under imposition).
    """
    used=tuple(s for k,s in enumerate(slots) if kind>>k&1)
    assert len(slots)==2 and kind in (1,2,3)
    M=Print(n,F,R).impose(used,q)
    if M is None:
        return 0
    G=Print(n,F,M)
    if not all(s in G.id for s in slots):
        return 0
    a,b=(G.id[s] for s in slots)
    if any({a,b}<=set(map(abs,c)) for c in G.clauses):
        return 0
    out=chooser(G)
    if out is None:
        return 0
    i,j,u,v=out
    if {a,b}!={i,j}:
        return 0
    vals=(u,v) if a==i else (v,u)
    return 1-2*(z^parity(kind&(vals[0]+2*vals[1])))
