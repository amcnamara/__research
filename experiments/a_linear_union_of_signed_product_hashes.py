"""Keep a whole signed choice when the two leading zero runs pay one width."""
from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, bits, parity
from one_signed_body_for_two_projection_widths import Pair, grouping, solve
from passive_histories_on_a_public_noise_verifier import read_source


def scale(j):
    return (3**j).bit_length()-1


class Combined(Pair):
    def __init__(self, n, clauses):
        if n < 3:
            raise ValueError
        self.names, self.source = n, tuple(clauses)
        self.B, self.T = grouping(n, self.source)
        self.field = Alphabet(n)
        self.t = max(3, n.bit_length()**2-1)
        self.D = 1+self.t*self.field.degree
        w = self.width_bits = (2*n+4).bit_length()
        self.q = 1 << w
        self.r = n//3
        self.J = self.r+1
        self.count = (self.r+1)*self.J
        self.L = (4*self.count-1).bit_length()
        self.L += self.L % 2
        self.sep = w+(self.q-1)*(n+1)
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
        offset = 1+w
        binary = [self.const]
        tern = [self.const]
        for j in range(self.q-1):
            y = offset
            for i,a in enumerate(bit):
                y = self.xor(y,self.land(a,offset+1+i))
            binary.append(self.land(binary[-1],-y))
            offset += n+1
        assert offset == 1+self.sep
        for j in range(self.J):
            z = self.digit(offset)
            offset += self.L
            for a in trit:
                b = self.digit(offset)
                offset += self.L
                ab = (self.xor(self.land(a[0],b[0]),self.land(a[1],b[1])),
                      self.xor(self.land(a[1],b[0]),self.land(a[0],b[1])))
                z = self.add3(z,ab)
            tern.append(self.land(tern[-1],-self.xor(*z)))
        assert offset == 1+self.start
        # u <= i+floor(log2(3**j)) for some two passing prefixes.
        ceilings = [-self.lt(self.constant(i,w),u) for i in range(self.q)]
        fail = self.const
        for j,t in enumerate(tern):
            for i,b in enumerate(binary):
                cap = ceilings[min(i+scale(j),self.q-1)]
                fail = self.land(fail,-self.land(self.land(b,t),cap))
        self.require(-fail)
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

    def history(self,R,B,T,mask,z):
        if not 0<=R<self.q or len(T)!=self.J or len(B)!=self.q-1:
            raise ValueError("wrong width or number of rows")
        out = list(bits(R,self.width_bits))
        for rows,d,w in ((B,self.names,1),(T,self.r,self.L)):
            for row in rows:
                if len(row)>d+1 or any(b not in range(1<<w) for b in row):
                    raise ValueError("malformed row")
                for b in row:
                    out.extend(bits(b,w))
                out.extend([0]*(w*(1+d-len(row))))
        return tuple(out)+bits(mask,self.D)+(z,)

    def parse(self,h):
        def val(i,w):
            return sum(a<<j for j,a in enumerate(h[i:i+w]))
        w = self.width_bits
        R = val(0,w)
        binary = [tuple(h[i:i+1+len(self.B)]) for i in range(w,self.sep,self.names+1)]
        raw = [val(self.sep+j*self.L,self.L) for j in range(self.count)]
        if (1<<self.L)-1 in raw:
            return None
        tern = [tuple(raw[i+a]%3 for a in range(1+len(self.T)))
                for i in range(0,self.count,self.r+1)]
        return R,binary,tern


def read(n,trials):
    empty = Combined(n,[])
    source = sorted(read_source(empty,trials[0]))
    p = Combined(n,source)
    h = tuple(a-1 for _,a,_ in trials[0][:p.prefix])
    if trials != public_rows(p,None,h):
        raise ValueError("mismatched layouts")
    data = p.parse(h)
    if data is None:
        return None
    R,B,T = data
    for j in range(p.J+1):
        i = max(0,R-scale(j))
        x = solve(p.B,p.T,source,(B[:i],T[:j]))
        if x is not None:
            assert p.verified(x)
            mask = sum(b<<k for k,b in enumerate(h[p.start:-1]))
            return x,h[-1]^parity(mask&p.field.tag(x,p.t))
    return None
