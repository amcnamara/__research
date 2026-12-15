"""Positive term certificates for the explicit iterated color map.

Order stages from the old output (dictator) toward the private columns.
Public constants are zero-based. The reserved last color is never a target.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import isqrt, comb

from forced_public_choices_in_two_activation_halves import ternary


def low_list(length, modulus):
    """Sherstov (3.5), (3.17), repeated to full copies. A finite tiny
    alphabet may fall back to the singleton. No small-size hardness assumed.
    """
    if length >= modulus:
        base = range(modulus)
    else:
        P = isqrt(isqrt(length))
        R = isqrt(length)-1
        base = [(r + s*pow(p,-1,modulus)) % modulus
                for p in range(P//2+1,P+1)
                if p>1 and modulus%p and all(p%d for d in range(2,isqrt(p)+1))
                for s in range(1,p) for r in range(1,R+1)]
        assert len(set(base)) == len(base) <= length
        if base:
            assert min(base)>0
        else:
            base = [1]
    return tuple(base)*(length//len(base))


@dataclass(frozen=True)
class Stage:
    groups: int
    span: int
    width: int
    outputs: int
    z: tuple

    def legal(self, j, positions):
        """The final index may repeat the penultimate index in the color case."""
        if (len(positions)!=self.width+1 or j not in range(self.outputs)
                or not all(s in range(self.span) for s in positions)):
            return False
        if not all(a<b for a,b in zip(positions[:-2],positions[1:-1])):
            return False
        if positions[-2]<positions[-1]:
            return True
        return (positions[-1]==positions[-2]<len(self.z)
                and sum(self.z[a] for a in positions[:-1])%(self.outputs+1)==j)

    def terms(self, j):
        for g in range(self.groups):
            for S in combinations(range(self.span),self.width+1):
                yield (g,*S)
            for S in combinations(range(len(self.z)),self.width):
                if sum(self.z[s] for s in S)%(self.outputs+1)==j:
                    yield (g,*S,S[-1])


def first_proof(stages, gadget, rows, j=0):
    if not stages:
        return next(((u,) for u in range(gadget)
                     if all(row >> (gadget*j+u) & 1 for row in rows)),None)
    head,*rest = stages
    for g,*S in head.terms(j):
        sub = [first_proof(rest,gadget,rows,g*head.span+x) for x in S]
        if all(sub):
            return (g,*S)+sum(sub,())
    return None


def integer_root(x, a, b):
    """floor(x^(a/b)) without floating-point logs."""
    y = x**a
    lo,hi = 0,1 << ((y.bit_length()+b-1)//b)
    while hi-lo>1:
        m = (hi+lo)//2
        if m**b<=y:
            lo = m
        else:
            hi = m
    return lo


def profile(t, levels):
    """One rounded set of parameters used with Theorem 4.5. Width is
    deliberately conservative. The tests check scaling, not hidden constants.
    """
    for i in range(levels):
        a,b = 2**i,3**i
        w = (200*b+a-1)//a
        span = integer_root(t,a,b)
        yield t,span,w,t*t
        t *= ((t-1).bit_length())**2


def production(t,levels):
    return tuple(Stage(g,n,w,N,low_list(n,N+1))
                 for g,n,w,N in profile(t,levels))


def slot(n, c):
    """Zero-based Public.alphabet offset of a sorted signed proper triple."""
    i,j,k = map(abs,c)
    assert 1<=i<j<k<=n
    rank = comb(n,3)-comb(n-i+1,3)+comb(n-i,2)-comb(n-j+1,2)+k-j-1
    return 8*rank+sum((v<0)<<(2-r) for r,v in enumerate(c))


def choose(stages, gadget, rows):
    """Read a true indexed term, working from the bottom up.
    An unrestricted group contributes one context-free proof, kept apart
    from the one-coordinate proofs. Never enumerate a DNF.
    """
    bottom = stages[-1].groups*stages[-1].span
    lookup = {}
    for j in range(bottom):
        for u in range(gadget):
            if all((r >> (j*gadget+u)) & 1 for r in rows):
                lookup[j] = (u,)
                break
    common = None
    for s in reversed(stages):
        used,free = {},None
        for g in range(s.groups):
            ids = [i for i in range(s.span)
                   if common or g*s.span+i in lookup][:s.width+1]
            if len(ids)<s.width:
                continue
            neutral = len(ids)>s.width
            if not neutral:
                if ids[-1]>=len(s.z):
                    continue
                j = sum(s.z[i] for i in ids)%(s.outputs+1)
                if j==s.outputs or j in used:
                    continue
                ids.append(ids[-1])
            proof = (g,*ids)+sum((common or lookup[g*s.span+i] for i in ids),())
            if neutral:
                free = proof
                break
            used[j] = proof
        lookup,common = used,free
    return common or lookup.get(0)


def split(width,word):
    """Bit widths of I,J,K, with I paying for each bit of the word."""
    shift = (word-1).bit_length()
    i = max((width-2*shift+2)//3,0)
    j = (width-i)//2
    return i,j,width-i-j


class Certificate:
    """Compile a positive derivation into one proper public 3-CNF.

    Integer wires are signed, DIMACS names start at one. Public sparse
    rows carry fixed names plus the distinct, variable private clauses.
    """
    def __init__(self, stages, k, gadget, prefix=0):
        assert k>=2 and gadget>0 and prefix>=0 and stages
        self.prefix = prefix
        self.mark = prefix+1
        self.n = self.mark
        self.ops = []
        self.const = self.fresh("true")
        self.requirements = [(self.const,)]
        self.banks = {}
        self.addr = []
        self.lookup = []
        self.k,self.gadget = k,gadget
        self.length = stages[-1].groups*stages[-1].span*gadget
        self.stages = tuple(stages)
        limit = 1
        for h in stages:
            assert h.outputs>=limit and h.groups>0 and h.span>=h.width+1 and h.width>0
            assert len(h.z)<=h.span and all(0<=x<=h.outputs for x in h.z)
            limit=h.groups*h.span
        self.node(self.stages,())
        rows = set()
        for c in self.requirements:
            c = set(c)
            if not any(-v in c for v in c):
                rows.update(ternary(tuple(c),self.n))
        self.base = frozenset(rows)
        assert not self.base.intersection(self.banks)
        assert self.n == self.mark+len(self.ops)
        assert len({slot(self.n,row) for row in rows|self.banks.keys()})==len(rows)+len(self.banks)

    def fresh(self,*op):
        self.n += 1
        self.ops.append(op)
        return self.n

    def require(self,*xs):
        self.requirements.append(xs)

    def gate(self,op,a,b):
        w = self.fresh(op,a,b)
        for i,j in product((0,1),repeat=2):
            value = i & j if op=="and" else i ^ j
            self.require(-a if i else a,-b if j else b,w if value else -w)
        return w

    def land(self,a,b):
        return self.gate("and",a,b)

    def xor(self,a,b):
        return self.gate("xor",a,b)

    def resize(self,bs,n):
        assert n>=len(bs)
        return tuple(bs)+(-self.const,)*(n-len(bs))

    def constant(self,v,n):
        assert 0<=v<1<<n
        return tuple(self.const if v>>i & 1 else -self.const for i in range(n))

    def lt(self,bs,cs):
        n = max(len(bs),len(cs))
        ans = -self.const
        for a,b in zip(self.resize(bs,n),self.resize(cs,n)):
            # If a and b differ, replace the low-bit comparison by b.
            ans = self.xor(ans,self.land(self.xor(a,b),self.xor(ans,b)))
        return ans

    def equal(self,bs,cs):
        n = max(len(bs),len(cs))
        ans = self.const
        for a,b in zip(self.resize(bs,n),self.resize(cs,n)):
            ans = self.land(ans,-self.xor(a,b))
        return ans

    def plus(self,bs,cs,n):
        out,carry = [],-self.const
        for a,b in zip(self.resize(bs,n),self.resize(cs,n)):
            t = self.xor(a,b)
            out.append(self.xor(t,carry))
            carry = self.xor(self.land(t,carry),self.land(a,b))
        return tuple(out)

    def joint(self,g,span,s):
        """Compute the zero-based index g*span+s, with no overflow."""
        width = ((1<<len(g))*span-1).bit_length()
        v = self.resize(s,width)
        if span&(span-1)==0:
            return self.resize(s,span.bit_length()-1)+tuple(g)
        for j in range(span.bit_length()):
            if span>>j & 1:
                v = self.plus(v,(-self.const,)*j+tuple(g),width)
        return v

    def guess(self,bound):
        n = (bound-1).bit_length()
        self.addr.append(bound)
        idx = len(self.addr)-1
        xs = tuple(self.fresh("guess",idx,i) for i in range(n))
        if bound<1<<n:
            self.require(self.lt(xs,self.constant(bound,n)))
        return xs

    def flags(self,bits):
        """Decoder prefixes are shared. Each output gets a distinct name."""
        if not bits:
            one = self.fresh("true")
            self.require(one)
            return (one,)
        current = (self.const,)
        for b in reversed(bits):
            current = tuple(self.land(a,bb) for a in current for bb in (-b,b))
        return current

    def parts(self,index,word=1):
        i,j,k = split(len(index),word)
        return index[:i], self.flags(index[i:i+j]), self.flags(index[i+j:])

    def color(self,s,h):
        """z[s] if s<n', zero otherwise. A separate bound checks use."""
        width = h.outputs.bit_length()
        X,B,C = self.parts(s,width)
        A = self.flags(X)
        values = h.z+(0,)*((1<<len(s))-len(h.z))
        out = tuple(self.fresh("read",s,values,r) for r in range(width))
        triples = []
        for r,bit in enumerate(out):
            U = [[self.land(a,lit) for a in A] for lit in (-bit,bit)]
            for k,c in enumerate(C):
                for j,b in enumerate(B):
                    for i in range(len(A)):
                        v = i+len(A)*(j+len(B)*k)
                        opposite = 1 ^ ((values[v]>>r)&1)
                        row = (-U[opposite][i],-b,-c)
                        self.require(*row)
                        triples.append((v,r,opposite,tuple(sorted(row,key=abs))))
        self.lookup.append((h,s,out,triples))
        return out

    def block(self,idx):
        X,B,C = self.parts(idx)
        for i in range(self.k):
            A = self.flags(X+(self.mark,))
            size = 1 << len(X)
            for c,z in enumerate(C):
                for b,y in enumerate(B):
                    for j,x in enumerate(A):
                        sign,v = divmod(j,size)
                        v += size*(b+len(B)*c)
                        if v>=self.length:
                            continue
                        row = tuple(sorted((-x,-y,-z),key=abs))
                        assert row not in self.banks
                        self.banks[row] = (sign,i,v)

    def node(self,stages,j):
        if not stages:
            self.block(self.joint(j,self.gadget,self.guess(self.gadget)))
            return
        h,*rest = stages
        g = self.guess(h.groups)
        S = [self.guess(h.span) for _ in range(h.width+1)]
        for u,v in zip(S[:-2],S[1:-1]):
            self.require(self.lt(u,v))
        broad = self.lt(S[-2],S[-1])
        self.require(broad,self.equal(S[-2],S[-1]))
        if len(h.z)<(1<<len(S[0])):
            self.require(broad,self.lt(S[-2],self.constant(len(h.z),len(S[0]))))
        colors = [self.color(x,h) for x in S[:-1]]
        size = ((h.width+1)*(h.outputs+1)).bit_length()
        total = ()
        for row in colors:
            total = self.plus(total,row,size)
        # j may have extra leading zeros from repeated fixed-width additions.
        for bit in j[size:]:
            self.require(-bit)
        matches = -self.const
        for q in range(h.width):
            candidate = self.plus(j[:size],self.constant(q*(h.outputs+1),size),size)
            matches = -self.land(-matches,-self.equal(total,candidate))
        self.require(broad,matches)
        for s in S:
            self.node(rest,self.joint(g,h.span,s))

    def active(self,rows):
        if len(rows)!=2 or any(len(v)!=self.k for v in rows):
            raise ValueError("wrong owner count")
        if any(not 0<=a<1<<self.length for v in rows for a in v):
            raise ValueError("owner data out of range")
        return self.base | {c for c,(b,i,j) in self.banks.items()
                            if not (rows[b][i]>>j)&1}

    def complete(self,history,b,proof,*,override=None):
        """A test may change one internal read and recompute every later gate."""
        if len(proof)!=len(self.addr) or any(v not in range(m)
                    for v,m in zip(proof,self.addr,strict=True)):
            raise ValueError("bad proof indices")
        if len(history)!=self.prefix or b not in (0,1):
            raise ValueError("bad header")
        x = [0,*history,b]
        def bit(j):
            return x[abs(j)] ^ (j<0)
        for op,*args in self.ops:
            if op=="true":
                val = 1
            elif op=="guess":
                i,r = args
                val = (proof[i]>>r)&1
            elif op=="read":
                address,values,r = args
                i = sum(bit(z)<<d for d,z in enumerate(address))
                val = (values[i]>>r)&1
            else:
                i,j = map(bit,args)
                val = i & j if op=="and" else i ^ j
            x.append(override[1] if override and override[0]==len(x) else val)
        return tuple(x[1:])


def rhs(c,enabled):
    raw = sum(2 if v>0 else -1 for v in c) + 10*(not enabled)
    return raw%3,raw%5


def public_rows(l,rows,history):
    """Both sparse signed right sides. Defaults outside the active set
    are the public domain, free-history and disabled-clause offsets.
    """
    if len(history)!=l.prefix or any(b not in (0,1) for b in history):
        raise ValueError("not a Boolean history")
    common = tuple(sorted((l.n+slot(l.n,c),*rhs(c,True)) for c in l.active(rows)))
    def trial(b):
        return tuple((i,1+x,1+x) for i,x in enumerate((*history,b)))+common
    return trial(0),trial(1)


def decode(l,trials,history):
    """Check exact agreement with the two public layouts. Reconstruct
    all indexed owner bits. Conflicting copies are outside this family.
    """
    if (len(trials)!=2 or len(history)!=l.prefix
            or any(b not in (0,1) for b in history)):
        raise ValueError("wrong history or trials")
    table = {l.n+slot(l.n,c):c for c in l.base|l.banks.keys()}
    for b,trial in enumerate(trials):
        if trial[:l.mark]!=tuple((i,1+t,1+t) for i,t in enumerate((*history,b))):
            raise ValueError("wrong marker row")
        if trial[l.mark:]!=trials[0][l.mark:]:
            raise ValueError("different activations")
    active = set()
    last = l.n-1
    for i,a,b in trials[0][l.mark:]:
        if i<=last or i not in table or (a,b)!=rhs(table[i],True):
            raise ValueError("unexpected offset")
        last = i
        active.add(table[i])
    if not l.base<=active:
        raise ValueError("missing gate")
    bits = {}
    for c,key in l.banks.items():
        w = int(c not in active)
        if bits.setdefault(key,w)!=w:
            raise ValueError("inconsistent copies")
    if len(bits)!=2*l.k*l.length:
        raise ValueError("missing private slot")
    return tuple(tuple(sum(bits[b,i,j]<<j for j in range(l.length))
                       for i in range(l.k)) for b in range(2))


def verify(l,history,b,trial,x):
    """Score the actual marked word on all active rows over both primes.
    Disabled offsets are the fixed defaults and give 10 to 13 mod 15.
    """
    if (len(x)!=l.n or any(v not in (0,1) for v in x)
            or x[:l.mark]!=(*history,b)):
        return False
    if trial[:l.mark]!=tuple((i,1+t,1+t) for i,t in enumerate(x[:l.mark])):
        return False
    table = {l.n+slot(l.n,c):c for c in l.base|l.banks.keys()}
    def nonzero(t,u):
        return (10*t+6*u)%15!=0
    for i,w in enumerate(x):
        if any((w-d)%15==0 for d in range(2,15)):
            return False
        offset = trial[i][1:] if i<l.mark else (-4,-4)
        if not nonzero(*[r+w-2 for r in offset]):
            return False
    for i,t,u in trial[l.mark:]:
        c = table[i]
        shift = sum((1 if v>0 else -1)*(x[abs(v)-1]-2) for v in c)
        if not nonzero(t+shift,u+shift):
            return False
    return True


def receive(l,history,trials):
    rows = decode(l,trials,history)
    answer = {}
    for b in (0,1):
        proof = choose(l.stages,l.gadget,rows[b])
        if proof:
            x = l.complete(history,b,proof)
            if not verify(l,history,b,trials[b],x):
                raise ValueError("failed public lift")
            answer[b] = x
    return answer
