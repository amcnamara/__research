"""One public table, two independent widths, binary answer and polarity."""
from collections import defaultdict
from itertools import product

from choosing_a_hash_for_signed_three_way_choices import ChoiceBody
from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, bits, parity
from passive_histories_on_a_public_noise_verifier import read_source


def grouping(n, clauses):
    """Greedy disjoint signed triples forced by their five excluded patterns."""
    forbidden = defaultdict(set)
    for c in clauses:
        key = tuple(sorted(abs(a)-1 for a in c))
        if len(set(key)) != 3 or len(c) != 3 or key[0] < 0 or key[-1] >= n:
            raise ValueError("not a proper clause")
        forbidden[key].add(sum(1 << key.index(-a-1) for a in c if a < 0))
    unused = set(range(n))
    groups = []
    for key, bad in sorted(forbidden.items()):
        if unused.issuperset(key):
            for s in range(8):
                if all((s ^ w) in bad for w in (0,3,5,6,7)):
                    groups.append((key,s))
                    unused.difference_update(key)
                    break
    return tuple(sorted(unused)), tuple(groups)


class Pair(ChoiceBody):
    def __init__(self, n, clauses):
        if n < 3:
            raise ValueError
        self.names, self.source = n, tuple(clauses)
        self.B, self.T = grouping(n, self.source)
        self.field = Alphabet(n)
        self.t = max(3, n.bit_length()**2-1)
        self.D = 1+self.t*self.field.degree
        w = self.width_bits = (n+1).bit_length()
        self.q = 1 << w
        self.r = n//3
        self.count = (self.r+1)*(self.q-1)
        self.L = (4*self.count-1).bit_length()
        self.L += self.L % 2
        self.sep = 2*w+(self.q-1)*(n+1)
        self.start = self.sep+self.L*self.count
        self.prefix = self.start+self.D+1
        self.n = self.mark = self.prefix+1
        self.addr, self.ops, self.banks = [], [], {}
        self.const = self.fresh("true")
        self.requirements = [(self.const,)]
        self.old = x = self.guess(1 << n)
        for row in self.source:
            self.require(*(x[abs(i)-1] if i>0 else -x[abs(i)-1] for i in row))
        bit = self.resize([x[i] for i in self.B],n)
        trit = [tuple(-x[k[j]] if s>>j&1 else x[k[j]] for j in (1,2))
                for k,s in self.T]
        trit.extend([(-self.const,-self.const)]*(self.r-len(self.T)))
        u = tuple(range(1,w+1))
        v = tuple(range(w+1,2*w+1))
        offset = 1+2*w
        for j in range(self.q-1):
            y = offset
            for i,a in enumerate(bit):
                y = self.xor(y,self.land(a,offset+1+i))
            self.require(-self.lt(self.constant(j,w),u),-y)
            offset += n+1
        assert offset == 1+self.sep
        for j in range(self.q-1):
            z = self.digit(offset)
            offset += self.L
            for a in trit:
                b = self.digit(offset)
                offset += self.L
                ab = (self.xor(self.land(a[0],b[0]),self.land(a[1],b[1])),
                      self.xor(self.land(a[1],b[0]),self.land(a[0],b[1])))
                z = self.add3(z,ab)
            on = self.lt(self.constant(j,w),v)
            for t in z:
                self.require(-on,-t)
        assert offset == 1+self.start
        power = self.resize(x,self.field.degree)
        square = self.times(power,power)
        tag = [self.const]
        for i in range(self.t):
            if i:
                power = self.times(power,square)
            tag.extend(power)
        answer = self.prefix
        for i,name in enumerate(tag):
            answer = self.xor(answer,self.land(1+self.start+i,name))
        self.require(-self.mark,answer)
        self.require(self.mark,-answer)
        active = set()
        for row in self.requirements:
            c = set(row)
            if not any(-a in c for a in c):
                active.update(ternary(tuple(c),self.n))
        self.base = frozenset(active)
        assert len({slot(self.n,row) for row in active})==len(active)

    def history(self, binary, tern, mask, z):
        """Constant first in every active row. Zero unused coefficients."""
        if max(len(binary),len(tern)) >= self.q:
            raise ValueError("width")
        out = []
        for rows in (binary,tern):
            out.extend(bits(len(rows),self.width_bits))
        for rows,d,p,w in ((binary,self.names,2,1),(tern,self.r,3,self.L)):
            for row in rows:
                if len(row)>d+1 or any(b not in range(p) for b in row):
                    raise ValueError("malformed input")
                for b in row:
                    out.extend(bits(b,w))
                out.extend([0]*(w*(1+d-len(row))))
            out.extend([0]*(w*(1+d)*(self.q-1-len(rows))))
        return tuple(out)+bits(mask,self.D)+(z,)

    def parse(self,h):
        def val(i,w):
            return sum(a<<j for j,a in enumerate(h[i:i+w]))
        w = self.width_bits
        u,v = val(0,w),val(w,w)
        block = self.names+1
        binary = [tuple(h[2*w+j*block:2*w+j*block+1+len(self.B)]) for j in range(u)]
        raw = [val(self.sep+j*self.L,self.L) for j in range(self.count)]
        if (1<<self.L)-1 in raw:
            return None
        tern = [tuple(raw[(self.r+1)*j+a]%3 for a in range(1+len(self.T)))
                for j in range(v)]
        return binary,tern


def eliminate(rows,k,p):
    basis = {}
    for v in rows:
        row = list(v)
        for j in range(1,k+1):
            if row[j]:
                if j not in basis:
                    basis[j] = [(x*pow(row[j],-1,p))%p for x in row]
                    break
                row = [(x-row[j]*y)%p for x,y in zip(row,basis[j],strict=True)]
        else:
            if row[0]:
                return None
    x = [1]+[0]*k
    for j in sorted(basis,reverse=True):
        x[j] = -sum(v*w for v,w in zip(x,basis[j],strict=True))%p
    return x[1:]


def constraints(p,coords,domain,k):
    """Obtain every equation on this constant-size table, then test its hull."""
    universe = list(product(range(p),repeat=len(coords)))
    hull = set(universe)
    eq = []
    for a in universe[1:]:
        def dot(y):
            return sum(u*v for u,v in zip(a,y,strict=True))%p
        t = dot(next(iter(domain)))
        if all(dot(y)==t for y in domain):
            hull = {y for y in hull if dot(y)==t}
            row = [(-t)%p]+[0]*k
            for i,u in zip(coords,a,strict=True):
                row[1+i] = u
            eq.append(row)
    if hull != domain:
        raise ValueError("nonaffine table")
    return eq


def unpack(B,T,u,v):
    x = sum(c<<i for i,c in zip(B,u,strict=True))
    for (key,s),j in zip(T,v,strict=True):
        x += sum(((((1<<j)^s)>>d)&1)<<i for d,i in enumerate(key))
    return x


def split(B,T,source):
    """Each relation may use both fields, but must split as a direct product."""
    lookup = {a:(0,i) for i,a in enumerate(B)}
    lookup.update({a:(1,j) for j,(k,_) in enumerate(T) for a in k})
    local = defaultdict(list)
    for c in source:
        key = {lookup[abs(x)-1] for x in c}
        local[tuple(tuple(sorted(i for p,i in key if p==t)) for t in (0,1))].append(c)
    bin_eq,ter_eq = [],[]
    for (I,J),rows in local.items():
        valid = set()
        for u in product(range(2),repeat=len(I)):
            for v in product(range(3),repeat=len(J)):
                x = unpack([B[i] for i in I],[T[j] for j in J],u,v)
                if all(any((x>>(abs(t)-1)&1)^(t<0) for t in c) for c in rows):
                    valid.add((u,v))
        if not valid:
            return None
        U,V = ({a[i] for a in valid} for i in (0,1))
        if len(U)*len(V)!=len(valid):
            raise ValueError("coupled table")
        bin_eq.extend(constraints(2,I,U,len(B)))
        ter_eq.extend(constraints(3,J,V,len(T)))
    return bin_eq,ter_eq


def solve(B,T,source,rows):
    if rows is None:
        return None
    eq = split(B,T,source)
    if eq is None:
        return None
    x = eliminate(eq[0]+rows[0],len(B),2)
    y = eliminate(eq[1]+rows[1],len(T),3)
    return None if x is None or y is None else unpack(B,T,x,y)


def read(n,trials):
    """Both signed layouts, activity defaults implicit. No supplied source or counts."""
    empty = Pair(n,[])
    source = sorted(read_source(empty,trials[0]))
    p = Pair(n,source)
    h = tuple(a-1 for _,a,_ in trials[0][:p.prefix])
    if trials != public_rows(p,None,h):
        raise ValueError("mismatched layouts")
    x = solve(p.B,p.T,source,p.parse(h))
    if x is None:
        return None
    mask = sum(b<<i for i,b in enumerate(h[p.start:-1]))
    assert p.verified(x)
    return x,h[-1]^parity(mask & p.field.tag(x,p.t))
