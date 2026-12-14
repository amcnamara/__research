"""Formal binary polynomial-calculus trace for one signed choice file.

Every inferred line is checked against already proved polynomials. Products
retain repeated variables. No Boolean reductions except by explicit lines.
Fresh variables have a signed binary gate printed with each definition.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import ceil, log2

from checking_every_gate_on_the_exclusive_choice_pin import grouped
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import fixture
from dynamic_degree_on_both_exclusive_choice_pins import positions
from local_prime_equations_for_a_first_public_prism_pair import pins
from matching_the_affine_syndromes_of_hidden_choice_blocks import read
from testing_public_signed_triples_without_a_complete_border import prohibited


ZERO = frozenset()
ONE = frozenset({()})


def bit(i):
    assert i
    return frozenset({(abs(i),)}) ^ (ONE if i < 0 else ZERO)


def total(terms):
    s = set()
    for t in terms:
        s.symmetric_difference_update(t)
    return frozenset(s)


def times(f, g):
    s = set()
    for a in f:
        for b in g:
            s.symmetric_difference_update([tuple(sorted(a+b))])
    return frozenset(s)


def degree(p):
    return max(map(len, p), default=0)


def corner(row):
    a, b, c = row
    assert len(set(map(abs, row))) == 3
    return times(bit(-a), times(bit(-b), bit(-c)))


class Trace:
    def __init__(self, rows, cap):
        self.cap = cap
        self.high = 0
        self.steps = 0
        self.lines = {ZERO}
        self.depth = {abs(a): 0 for row in rows for a in row}
        self.top = max(self.depth)
        self.kind = Counter()
        self.new_rows = []
        self.gates = []
        for row in rows:
            self.give(corner(row))

    def give(self, p):
        self.high = max(self.high, degree(p))
        assert self.high <= self.cap
        self.lines.add(p)
        return p

    def field(self, i):
        p = bit(i)
        assert abs(i) in self.depth
        return self.give(p ^ times(p,p))

    def prove(self, target, *terms):
        """Each term is an old row, or (old row, polynomial multiplier)."""
        actual = set()
        work = 0
        for term in terms:
            if isinstance(term, tuple):
                p, q = term
                assert p in self.lines
                if p and q:
                    self.high = max(self.high, degree(p)+degree(q))
                    assert self.high <= self.cap
                    work += sum(1+len(m) for m in q)
                    actual.symmetric_difference_update(times(p,q))
            else:
                assert term in self.lines
                actual.symmetric_difference_update(term)
                work += 1
        assert actual == target, (actual ^ target, self.high)
        self.steps += max(0, work-1)
        return self.give(target)

    def xor_line(self, a,b,c):
        eq = bit(a)^bit(b)^bit(c)
        return self.prove(eq, *(corner(r) for r in prohibited(
            (a,b,c), lambda x: sum(x)%2)))

    def and_line(self, a,b,c):
        x,y,z = bit(a),bit(b),bit(c)
        return self.prove(z ^ times(x,y), corner((-a,-b,c)),
                          times(z,bit(-a)), (times(z,bit(-b)),x))

    def gate(self, kind, a,b):
        self.top += 1
        c = self.top
        assert abs(a) != abs(b)
        assert kind in ('and','xor')
        self.kind[kind] += 1
        self.depth[c] = max(self.depth[abs(a)], self.depth[abs(b)])+(kind=='and')
        self.gates.append((kind,a,b,c))
        if kind == 'xor':
            rows = list(prohibited((a,b,c),lambda x: sum(x)%2))
        else:
            rows = [(-a,-b,c),(a,-c,self.pad),(b,-c,self.pad)]
        self.new_rows.extend(rows)
        for r in rows:
            self.give(corner(r))
        if kind == 'xor':
            self.xor_line(a,b,c)
        else:
            for i in (a,b):
                p = times(bit(-i),bit(c))
                self.prove(p, corner((i,-c,self.pad)), (bit(self.pad),p))
            self.and_line(a,b,c)
        return c

    def xor(self, terms):
        """Balanced XOR, returning one signed name and proving the sum."""
        current = list(terms)
        original = total(map(bit,current))
        while len(current) > 1:
            nxt = []
            pairs = []
            for j in range(1,len(current),2):
                a,b = current[j-1:j+1]
                c = self.gate('xor',a,b)
                pairs.append(bit(a)^bit(b)^bit(c))
                nxt.append(c)
            if len(current)%2:
                nxt.append(current[-1])
            self.prove(original ^ total(map(bit,nxt)),
                       original ^ total(map(bit,current)), *pairs)
            current = nxt
        return current[0]

    def replay(self, word):
        w = dict(word)
        for op,a,b,c in self.gates:
            u,v = w[abs(a)]^(a<0), w[abs(b)]^(b<0)
            assert c not in w
            w[c] = u&v if op == 'and' else u^v
        assert set(w) == set(self.depth)
        assert all(any(w[abs(x)]==(x>0) for x in row) for row in self.new_rows)
        return w


class Span:
    """Only linear combinations. Prefer the private signed wires."""
    def __init__(self, proof, primary):
        self.proof = proof
        self.table = {}
        self.order = {x:i+1 for i,x in enumerate(sorted(map(abs,primary)))}
        self.stride = len(primary)+1

    def key(self, m):
        if not m:
            return 0
        i = m[0]
        if i not in self.order:
            assert len(m)==1
            return self.stride**2+i
        assert len(m)<=2
        j = self.order[m[1]] if len(m)==2 else 0
        return self.order[i]*self.stride + j

    def reduce(self, p, want=False):
        # Bit-packed search and a separate termwise proof check.
        v = sum(1<<self.key(m) for m in p)
        used = []
        while v:
            h = v.bit_length()-1
            if h not in self.table:
                assert not want
                q = total([p,*used])
                self.table[h] = v,self.proof.prove(q,p,*used)
                return
            mask,old = self.table[h]
            used.append(old)
            v ^= mask
        if want:
            self.proof.prove(p,*used)


def signed_inputs(proof, printed, keys, forms, k, pin):
    """The proof writer uses the chart. Every row used is proved."""
    fixed = pins(printed)
    assert len(fixed) == 3
    padrows = [r for r in printed if set(map(abs,r)) == fixed.keys()]
    for i,b in fixed.items():
        proof.prove(bit(-i if b else i),
                    *(corner(r) for r in padrows if (i if b else -i) in r))
    first = min(fixed)
    proof.pad = -first if fixed[first] else first
    for row in printed:
        pads = [x for x in row if abs(x) in fixed]
        if len(pads)!=1:
            continue
        pad, = pads
        assert bit(pad) in proof.lines
        a,b = [x for x in row if x!=pad]
        p = times(bit(-a),bit(-b))
        proof.prove(p, corner(row), (bit(pad),p))

    ids = set(map(abs,keys))
    S = Span(proof,keys)
    groups = grouped(printed,fixed)
    for a,b,c,d in sorted(groups['xor']):
        S.reduce(proof.xor_line(a,b,-c if d else c))
    for row in sorted(groups[3]):
        c, = [x for x in row if abs(x) not in ids]
        a,b = [-x for x in row if x!=c]
        S.reduce(proof.and_line(a,b,c))
    for a in keys:
        S.reduce(proof.field(a))

    aliases, primary_values = [], []
    for f in forms:
        terms = [keys[i] for i in positions(f>>1)]
        if f&1:
            terms[0] = -terms[0]
        aliases.append(proof.xor(terms))
        primary_values.append(total(map(bit,terms)))
    raw = [bit(x) for x in aliases]
    rel = [a^b for a,b in zip(raw,primary_values)]
    assert all(p in proof.lines for p in rel)

    for i in range(k+1):
        places = range(i,k*(k+1),k+1)
        ix = [*places] + ([len(raw)-1] if i==k else [])
        b = ONE if i<k else ZERO
        equation = total(primary_values[q] for q in ix)^b
        S.reduce(equation,True)
        proof.prove(total(raw[q] for q in ix)^b,equation,*(rel[q] for q in ix))
    if pin is not None:
        b = ONE if pin else ZERO
        S.reduce(primary_values[-1]^b,True)
        proof.prove(raw[-1]^b, primary_values[-1]^b,rel[-1])
    for j in range(k):
        for i in reversed(range(k)):
            a = j*(k+1)+i
            tail = list(range(a+1,(j+1)*(k+1)))
            g = total(raw[t] for t in tail)
            base = times(primary_values[a],total(primary_values[t] for t in tail))
            S.reduce(base,True)
            tail_rel = proof.prove(total(rel[t] for t in tail),*(rel[t] for t in tail))
            guard = proof.prove(times(raw[a],g),base,
                                (rel[a],g),(tail_rel,primary_values[a]))
            for b in tail:
                proof.prove(times(raw[a],raw[b]),(guard,raw[b]),
                            (proof.field(aliases[b]),raw[a]),
                            *((times(raw[b],raw[t]),raw[a]) for t in tail if t!=b))
    return aliases,primary_values


def coeff(p,d):
    return p[d] if 0<=d<len(p) else ZERO


def splits(a,b,d):
    return ((i,d-i) for i in range(max(0,d+1-len(b)), min(d+1,len(a))))


def conv(a,b):
    return [total(times(a[i],b[j]) for i,j in splits(a,b,d))
            for d in range(len(a)+len(b)-1)]


def add(a,b):
    return [coeff(a,i)^coeff(b,i) for i in range(max(len(a),len(b)))]


def lift(proof, target, *pieces):
    """Coefficientwise proof including all would-be high coefficients."""
    sizes = [len(target)] + [len(a)+len(b)-1 for a,b in pieces]
    for d in range(max(sizes)):
        proof.prove(coeff(target,d),*((a[i],b[j]) for a,b in pieces
                                      for i,j in splits(a,b,d)))
    return target


def literal(p):
    (i,), = p-{()}
    return -i if () in p else i


def combine(proof, a,b, name):
    if not name:
        return conv(a,b)
    out = []
    for d in range(len(a)+len(b)-1):
        pairs = list(splits(a,b,d))
        names = [proof.gate('and',literal(a[i]),literal(b[j])) for i,j in pairs]
        val = bit(proof.xor(names))
        raw = total(times(a[i],b[j]) for i,j in pairs)
        proof.prove(val^raw, val^total(map(bit,names)),
                    *(bit(u)^times(a[i],b[j]) for u,(i,j) in zip(names,pairs)))
        out.append(val)
    return out


def rectangle(proof,x,y,l,u,v,r,a,b,c):
    """l=xy, r=uv, a=xu, b=yv, c=lr imply c=ab at degree three.

    The cubic coefficient products cancel in y*r + u*b before the
    multiplication by x. No extra gates for mixed subsets are needed.
    """
    mid = lift(proof,add(conv(y,r),conv(u,b)),
               (add(r,conv(u,v)),y),(add(b,conv(y,v)),u))
    return lift(proof,add(c,conv(a,b)),(add(c,conv(l,r)),[ONE]),
                (add(l,conv(x,y)),r),(mid,x),(add(a,conv(x,u)),b))


def products(proof, X, k, block):
    """Index singleton polynomials by (i,i), prefixes by (0,i)."""
    def leaf(j):
        values = {}
        sx = None
        sofar = ZERO
        for i in range(k+1):
            chi = X[(k+1)*j+i]
            v = bit(chi)
            b = [ONE^v,v]
            values[i,i] = b
            proof.field(chi)
            if i:
                t = bit(sx)
                w = proof.gate('xor',sx,chi)
                h = proof.prove(times(t,v),(t^sofar,v),
                                *(times(bit(X[(k+1)*j+y]),v) for y in range(i)))
                f = t^v^bit(w)
                proof.prove(bit(w)^sofar^v, f,t^sofar)
                c = [bit(-w),bit(w)]
                loss = add(c,conv(values[0,i-1],b))
                lift(proof,loss,([f,f],[ONE]),([h,ZERO,h],[ONE]))
                values[0,i] = c
                sx = w
            else:
                sx = chi
            sofar ^= v
        return values

    def join(left,right,name):
        lo,cut,L = left
        cut2,hi,R = right
        assert cut==cut2
        Q = {g:combine(proof,L[g],R[g],name) for g in L}
        for g,z in Q.items():
            vl,vr = L[g],R[g]
            rule = add(z,conv(vl,vr))
            proof.prove(ONE^total(z), *rule, (ONE^total(vl),total(vr)), ONE^total(vr))
            if g[0] == g[1]:
                for j in range(lo,hi):
                    x = bit(X[(k+1)*j+g[0]])
                    fst,snd = (vl,vr) if j<cut else (vr,vl)
                    proof.prove(times(z[0],x), (rule[0],x),
                                (times(fst[0],x),snd[0]))
        for i in range(1,k+1):
            keys = [(0,i-1),(i,i),(0,i)]
            rectangle(proof,*(group[g] for group in (L,R,Q) for g in keys))
        return lo,hi,Q

    def fold(parts,name):
        if len(parts)==1:
            return parts[0]
        m = len(parts)//2
        return join(fold(parts[:m],name),fold(parts[m:],name),name)
    leaves = [(j,j+1,leaf(j)) for j in range(k)]
    chunks = [fold(leaves[i:i+block],True) for i in range(0,k,block)]
    return fold(chunks,False)[2]


def forced(proof, Q, X, k, pin, expr):
    for i in range(k):
        b = Q[i,i]
        row = [bit(X[j*(k+1)+i]) for j in range(k)]
        proof.prove(b[0], (ONE^total(row),b[0]), *(times(b[0],x) for x in row))
        if i:
            a,c = Q[0,i-1],Q[0,i]
            rule = add(c,conv(a,b))
            for d in range(i+1):
                proof.prove(c[d], rule[d],
                            *((a[u],b[v]) if u<i else (b[v],a[u])
                              for u,v in splits(a,b,d)))
    a,b,c = Q[0,k-1],Q[k,k],Q[0,k]
    rule = add(c,conv(a,b))
    final = [bit(X[j*(k+1)+k]) for j in range(k)]
    for x in final:
        for d in range(k+1):
            proof.prove(times(c[d],x), (rule[d],x),
                        *((a[u],times(b[v],x)) if u<k else (times(b[v],x),a[u])
                          for u,v in splits(a,b,d)))
        proof.prove(x, (ONE^total(c),x), *(times(q,x) for q in c))
    z = bit(X[-1])
    proof.prove(z,z^total(final),*final)
    if pin==1:
        return proof.prove(ONE,z,ONE^z)
    i = -1 if pin is None else k
    return proof.prove(expr[i],bit(X[i]),expr[i]^bit(X[i]))


def run(k,pin,sign,h=None):
    if h is None:
        h = ceil(log2(k))
    assert 0<=h<=ceil(log2(k))
    r = ceil(k/(1<<h))
    _,_,_,rows,_,keys,forms = fixture(k,pin,sign)
    proof = Trace(rows,2*r+1)
    X,expr = signed_inputs(proof,rows,keys,forms,k,pin)
    Q = products(proof,X,k,1<<h)
    target = forced(proof,Q,X,k,pin,expr)
    assert ONE in proof.lines if pin==1 else ONE not in proof.lines
    assert int(pin==1)==int(target==ONE) and target
    assert max(proof.depth.values())==h
    assert len(proof.new_rows)==4*proof.kind['xor']+3*proof.kind['and']
    status,w,_ = read(rows)
    if pin==1:
        assert status=='empty'
    else:
        assert status=='verified'
        assert all(any(w[abs(v)]==(v>0) for v in row) for row in rows)
        physical = proof.replay(w)
        assert not sum(all(physical[i] for i in m) for m in target)%2
    print('k,pin,sign,h,base,AND,XOR,fresh,degree,steps,target terms', k,pin,sign,h,
          len(rows),proof.kind['and'],proof.kind['xor'],len(proof.new_rows),
          proof.high,proof.steps,len(target),flush=True)
    return proof,target


if __name__=='__main__':
    for k in range(2,6):
        for sign,pin in product((0,1),(None,0,1)):
            run(k,pin,sign)
    for h in (0,1):
        for pin in (None,0,1):
            run(3,pin,0,h)
