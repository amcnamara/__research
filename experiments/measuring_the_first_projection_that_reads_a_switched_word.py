"""The exact number of residual combinations needed for the real t-bit trial.

Full effect of one sign after a joint count modulo two. All inputs, gates
and measurements use the same numbering in the two worlds before transport.
Use --full to rescore both physical prints.
"""

from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv
from unittest.mock import patch

from charging_an_affine_bucket_on_the_genuine_signed_pair import (
    parity, relabel, rename, root_characters, satisfied, ternary,
)
from repairing_the_helpers_after_changing_an_old_pad import bit, loss, physical


def toggle(table, event):
    if event in table:
        table.remove(event)
    else:
        table.add(event)


def span(cols):
    table = {0: 0}
    for j, col in enumerate(cols):
        table.update({x ^ col: h | (1 << j) for x, h in table.items()})
    return table


def dot(cols, word):
    v = 0
    while word:
        v ^= cols[(word & -word).bit_length() - 1]
        word &= word - 1
    return v


class Old:
    def __init__(self, length, blocks, signs, setting):
        assert length >= 2 and blocks >= 1 and signs >= 1
        self.length, self.blocks, self.signs = length, blocks, signs
        self.setting = setting
        self.order = 2 * length - 1
        self.M = self.order * blocks
        self.all = (1 << self.M) - 1
        self.n = 3
        self.rows, self.ops, self.raw, self.units = [], [], [], []
        self.names = []
        self.live = [None]
        for j in range(1, 4):
            self.rows.extend(ternary((-j,), 3))

        for _ in range(blocks):
            a = [self.fresh() for _ in range(length)]
            b = [self.fresh() for _ in range(length)]
            self.raw.extend(a+b)
            p = [self.gate("and", i, j) for i, j in zip(a, b)]
            z = self.gate("xor", p[0], a[0])
            r = [self.gate("xor", z, a[1])]
            r.extend(self.gate("xor", p[i], a[(i+1) % length]) for i in range(1, length))
            g = [None]+[self.gate("and", b[0], b[i]) for i in range(1, length)]
            self.names.append((a, b, p, z, r, g))
            # Of the four padded copies only the (+,+) pads can lose.
            for i in r+[-j for j in g[1:]]:
                self.units.append(len(self.rows))
                self.rows.extend(ternary((-i,), self.n))
            first = self.live[-1]
            self.live.append(b[0] if first is None else self.gate("and", first, b[0]))

        self.switched = []
        self.changed = []
        c = self.live[-1]
        for j in range(signs):
            w = self.fresh()
            self.switched.append(w)
            self.rows.extend(ternary((c,-w), self.n))
            self.changed.append(len(self.rows))
            pos = setting >> j & 1
            self.rows.append((-c,w if pos else -w,1))
            self.ops.append(("and", c, c if pos else 1, w))
        self.final = [(i,j,self.gate("and",x,y)) for (i,x),(j,y) in
                      combinations(enumerate(self.switched), 2)]
        assert all(len(set(map(abs,row))) == 3 for row in self.rows)
        assert len(self.units) == self.M

    def fresh(self):
        self.n += 1
        return self.n

    def gate(self, kind, x, y):
        z = self.fresh()
        self.ops.append((kind, x, y, z))
        for a,b in product(range(2),repeat=2):
            c = a ^ b if kind=="xor" else a & b
            self.rows.append((x*(-1)**a,y*(-1)**b,z*(-1)**(1-c)))
        return z

    def complete(self, assignment, verify=False):
        w = sum((assignment >> j & 1) << (k-1) for j,k in enumerate(self.raw))
        for kind,i,j,k in self.ops:
            x, y = bit(w,i), bit(w,j)
            w |= (x ^ y if kind=="xor" else x & y) << (k-1)
        v = 0
        for j, (a,b,p,z,r,g) in enumerate(self.names):
            h = sum(bit(w,i) << k for k,i in enumerate(r))
            h |= sum((1 ^ bit(w,i)) << (self.length+k) for k,i in enumerate(g[1:]))
            v |= h << (j*self.order)
        if verify:
            failed = [j for j,row in enumerate(self.rows) if loss([row],w)]
            assert failed == [k for i,k in enumerate(self.units) if v>>i&1]
        return w, v

    def inverse(self, v):
        """Only the all-emitting slice. Its zero is the only actual word."""
        raw, L = 0, self.length
        for j in range(self.blocks):
            y = v >> (j*self.order)
            b = 1 | sum((1 ^ (y >> (L+i-1) & 1)) << i for i in range(1,L))
            a = [None, y & 1]
            for i in range(1,L):
                value = (y>>i&1) ^ (a[i] & (b>>i&1))
                if i==L-1:
                    a[0] = value
                else:
                    a.append(value)
            raw |= (sum(x<<i for i,x in enumerate(a)) | (b<<L)) << (j*2*L)
        w,y = self.complete(raw,True)
        assert v == y and bit(w,self.live[-1])
        return w

    def omitting(self, chosen):
        pattern = 1 | (((1 << (self.length-1))-1) << self.length)
        return self.all ^ sum(pattern << (j*self.order) for j in chosen)

    def top(self, cols):
        # a[0] and its product p[0], plus p[-1] whose second factor is b[-1].
        return [cols[a[0]] ^ cols[p[0]] ^ cols[p[-1]]
                for a,b,p,z,r,g in self.names]

    def counts(self, cols, keep, target=0):
        """Address histogram modulo two. No promise on the retained signs.

        For site i, delay charging a[i+1] itself until its own step, and
        on the closing edge of the cycle reuse the fixed first bit.
        """
        assert not target & ~keep
        states = {(1,cols[0])}
        for j,(a,b,p,z,r,g) in enumerate(self.names):
            step = {(c,v,u,h,u) for c,v in states for u,h in product(range(2),repeat=2)}
            for i in range(self.length):
                nxt = set()
                t = self.order*j+i
                for c,v,first,emit,x in step:
                    for y in ([emit] if i==0 else [0,1]):
                        addition = (cols[a[i]]*x) ^ (cols[b[i]]*y) ^ (cols[p[i]]*(x&y))
                        if i:
                            k = t+self.length-1
                            if keep >> k & 1 and (target>>k&1) != (1 ^ (emit&y)):
                                continue
                            addition ^= cols[g[i]]*(emit&y)
                        else:
                            addition ^= cols[z]*((x&y)^x)
                        for follow in ([first] if i==self.length-1 else [0,1]):
                            out = (x&y)^follow^(x if i==0 else 0)
                            if keep >> t & 1 and target>>t&1 != out:
                                continue
                            updated = v ^ addition ^ (cols[r[i]]*out)
                            toggle(nxt,(c,updated,first,emit,follow))
                step = nxt
            states = set()
            for c,v,first,emit,_ in step:
                carry = c & emit
                if j:
                    v ^= cols[self.live[j+1]]*carry
                toggle(states,(carry,v))

        ans = set()
        for c,v in states:
            value = self.setting if c else 0
            for j,w in enumerate(self.switched):
                v ^= cols[w]*(value>>j&1)
            for i,j,k in self.final:
                v ^= cols[k]*(value>>i&value>>j&1)
            toggle(ans,v)
        return ans

def exact_small():
    rng = Random(1878)
    for L,D in ((2,2),(3,1),(4,1),(5,1)):
        pairs = [Old(L,D,3,s) for s in (0,1)]
        ref = pairs[0]
        assert [i for i,(x,y) in enumerate(zip(*(b.rows for b in pairs))) if x!=y] == [ref.changed[0]]
        tables = [[p.complete(i,True) for i in range(1 << len(p.raw))] for p in pairs]
        scale = 1<<ref.M
        rows = []
        for p,words in zip(pairs,tables):
            # Check all raw and helper first moments over every fiber.
            assert [w for w,v in words if not v] == [p.inverse(0)]
            assert sorted(v for w,v in words if bit(w,p.live[-1])) == list(range(scale))
            table = [0]*scale
            for w,v in words:
                table[v] ^= 1 | (w<<1)
            rows.append(table)
        delta = 1 << ref.switched[0]
        assert all(x^y==delta for x,y in zip(*rows))
        # For every one-dimensional missing direction this proves equality
        # after any proper affine compression on all output fibers.
        assert all(rows[0][y]^rows[0][y^u] == rows[1][y]^rows[1][y^u]
                   for y in range(scale) for u in range(1,scale))
        for _ in range(25):
            cols = [rng.getrandbits(4) for _ in range(ref.n+1)]
            keep = rng.randrange(scale)
            target = keep & rng.randrange(scale)
            for p,words in zip(pairs,tables):
                check = set()
                for w,v in words:
                    if (v&keep)==target:
                        toggle(check,dot(cols,2*w+1))
                assert p.counts(cols,keep,target)==check
        print("length, blocks, old bits, clauses, inputs per sign, paired first moments",
              L,D,ref.n,len(ref.rows),len(tables[0]),scale*(scale-1))

    # Compare an arbitrary dense binary compression and the sharp one.
    p0,p1 = pairs = [Old(2,2,2,i) for i in range(2)]
    words = [[p.complete(i) for i in range(256)] for p in pairs]
    for j in range(128):
        taps = [rng.getrandbits(2) for _ in range(p0.n+1)]
        labels = [rng.getrandbits(3) for _ in range(p0.M)]
        sets = []
        for table in words:
            answers = set()
            for w,v in table:
                toggle(answers,(dot(taps,2*w+1),dot(labels,v)))
            sets.append(answers)
        assert sets[0]==sets[1]
    query = [0]*(p0.n+1)
    query[p0.switched[0]]=1
    query[p0.names[0][0][0]]=2
    k = p0.omitting([0])
    assert k.bit_count()==4
    diff = p0.counts(query,k) ^ p1.counts(query,k)
    assert diff==set(range(4))
    print("mixed two-bit parity histograms matched at rank three",128,
          "at rank four changed",len(diff))


def acquire(t, template, cols, ask):
    """Public data, a zero-switch calibration and only the parity of
    address zero after a chosen set of retained literal tests. No true bit.
    """
    ref = Old(template.length,template.blocks,template.signs,0)
    labels = ref.top(cols)
    chosen = []
    for j,z in enumerate(labels):
        if z not in span([labels[h] for h in chosen]):
            chosen.append(j)
    if len(chosen)!=t:
        return None
    change = 0
    for j in chosen:
        mask = ref.omitting([k for k in chosen if k!=j])
        assert mask.bit_count() == ref.M-ref.length*(t-1)
        bit_value = ask(mask) ^ (0 in ref.counts(cols,mask))
        if bit_value:
            change ^= labels[j]
    return change ^ dot(cols,2*ref.inverse(0)+1)


def test_parities(p, raw, t):
    cols = list(map(physical.fold,raw)) if t==5 else raw
    ref = Old(p.length,p.blocks,p.signs,0)
    def ask(keep):
        return 0 in p.counts(cols,keep)
    received = acquire(t,ref,cols,ask)
    assert received==dot(cols,(2*p.inverse(0)+1))
    return received


def growing():
    rng=Random(12718)
    for L,D,t,s in ((3,7,5,7),(8,9,6,11),(21,33,7,12)):
        p=Old(L,D,s,(1<<s)-1)
        for _ in range(200):
            cols=[rng.getrandbits(25 if t==5 else t) for _ in range(p.n+1)]
            top=p.top(list(map(physical.fold,cols)) if t==5 else cols)
            if len(span(top))==1<<t:
                break
        address=test_parities(p,cols,t)
        print("input count, all tests, retained tests, genuine address",
              len(p.raw),p.M,p.M-L*(t-1),address)


def signed(full):
    L,D,s,t=2,6,7,5
    ref=Old(L,D,s,0)
    # Use the first seed giving independent top columns, full
    # address coverage, and opposite first readings for theta 0,1.
    for seed in range(1878,2100):
        rng=Random(seed)
        raw=[rng.getrandbits(25) for _ in range(ref.n+1)]
        cols=list(map(physical.fold,raw))
        if len(span(ref.top(cols)))!=32:continue
        labels=[dot(cols,2*Old(L,D,s,i).inverse(0)+1) for i in range(1<<s)]
        if len(set(labels))==32 and labels[0]^labels[1]==1:
            break
    else:
        raise AssertionError("missing control")
    counts=Counter(labels)
    assert len(counts)==32 and sum(counts.values())==1<<s
    print("signed seed, top, true addresses, multiplicities",seed,
          ref.top(cols),labels[:2],min(counts.values()),max(counts.values()))
    # Check every theta at the boundary. An additional missing check kills the difference
    # at all measured addresses. Check each possible omitted check.
    cases=0
    for j in combinations(range(D),t-1):
        kept=ref.omitting(j)
        table={m:ref.counts(cols,m) for m in
               [kept^(1<<h) for h in range(ref.M) if kept>>h&1]}
        for choice in (1,37,91,127):
            p=Old(L,D,s,choice)
            for m,values in table.items():
                assert m.bit_count()==ref.M-L*(t-1)-1 and p.counts(cols,m)==values
                cases+=1
    print("all-address equalities one step below",cases)
    assert all(test_parities(Old(L,D,s,i),raw,t)==z for i,z in enumerate(labels))
    print("recoveries at the first possible retained rank",128,ref.M-L*(t-1))

    for theta in (0,1):
        p=Old(L,D,s,theta)
        w=p.inverse(0)
        assert loss(p.rows,w)==0
        val=[0]+[3*bit(w,i) for i in range(1,p.n+1)]
        def encode(seed,paired):
            return (),raw,val,[0]*len(val),p.rows
        pad=4096
        with patch.object(physical,"encoding",encode), patch.object(physical,"PAIRS",()), \
             patch.object(physical,"PAD",pad):
            _,_,data,_ = physical.make(1878,False)
        C,true,address,last=data
        assert address==labels[theta] and loss(C,true)==0
        if not full:continue
        late=physical.late
        with patch.object(late,"PAD",pad):
            f,start=late.circuit(400,source=lambda:data)
        n,C=f.full()
        names,signed_rows=rename(n,C,Random(1878))
        mask=sum(1<<(abs(names[f.tags[i,i]])-1) for i in range(8)
                 if root_characters()>>i&1)
        first,second=(relabel(x,names) for x in f.pair(start))
        assert first!=second and satisfied(signed_rows,first,second)
        answer=parity(mask&(first^second))
        fresh = [parity(root_characters() & late.chord(f.direct(
            f.raw(late.X[i%8] | ((i>>3)<<6)),positions=True))) for i in range(32)]
        assert fresh==[1-(z&1) for z in range(32)] and answer==fresh[address]
        # The renaming and the order are identical. Record the exact
        # changed literal, and compare the complete packed streams.
        from array import array
        stream=array("i",(t for row in signed_rows for t in row))
        if not theta:
            original=stream
        else:
            assert len(original)==len(stream)
            changes=[(i,x,y) for i,(x,y) in enumerate(zip(original,stream)) if x!=y]
            assert len(changes)==1 and changes[0][1]==-changes[0][2]
            print("changed signed literal",changes[0])
        print("sites, signed clauses, true answer, diagonal separates, fresh count",
              n,len(signed_rows),address,answer,sum(fresh))
        del C, names, signed_rows, f, stream


if __name__=="__main__":
    exact_small()
    growing()
    signed("--full" in argv)
