"""Precision versus measured rank on the switched old ternaries.

At most one extra, possibly dense, linear combination in addition to unit
restrictions in each query. Values at the true solution are verifier-only.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

from measuring_the_first_projection_that_reads_a_switched_word import (
    Old, bit, dot, parity, physical, relabel, rename, root_characters, satisfied, span,
)


@dataclass(frozen=True)
class Query:
    zero: int
    mixed: int = 0

    def rank(self):
        assert not self.mixed or self.mixed & ~self.zero
        return self.zero.bit_count() + bool(self.mixed)


def histogram(p, cols, query):
    """Count actual inputs. Use zero right sides and one added parity bit."""
    keep, extra = query.zero, query.mixed
    states = Counter({(1, cols[0], 0): 1})
    for j, (a,b,products,z,y,gates) in enumerate(p.names):
        start = {(c,v,h,s,t,s): n for (c,v,h),n in states.items()
                 for s,t in product(range(2),repeat=2)}
        for i in range(p.length):
            nxt = Counter()
            ra = 1 << (j*p.order+i)
            rb = (ra << (p.length-1)) if i else 0
            for (c,v,h,first,emit,x),n in start.items():
                for u in ([emit] if not i else [0,1]):
                    add = (cols[a[i]]*x) ^ (cols[b[i]]*u) ^ (cols[products[i]]*(x&u))
                    if i:
                        add ^= cols[gates[i]]*(emit&u)
                    else:
                        add ^= cols[z]*((x&u)^x)
                    for follow in ([first] if i+1==p.length else [0,1]):
                        out = (x&u)^follow^(x if not i else 0)
                        losses = (rb*(1-(emit&u))) | (ra*out)
                        if losses & keep:
                            continue
                        v1 = v ^ add ^ (cols[y[i]]*out)
                        nxt[c,v1,h^parity(losses&extra),first,emit,follow] += n
            start = nxt
        states = Counter()
        for (c,v,h,first,emit,_),n in start.items():
            c &= emit
            if j:
                v ^= c*cols[p.live[j+1]]
            states[c,v,h] += n
    answer = Counter()
    for (c,v,h),n in states.items():
        if h:
            continue
        w = p.setting if c else 0
        for j,col in enumerate(p.switched):
            v ^= cols[col]*(w>>j&1)
        for i,j,col in p.final:
            v ^= cols[col]*(w>>i & w>>j & 1)
        answer[v] += n
    return answer


def independent(labels, length):
    used = []
    for i in range(len(labels)):
        if labels[i] not in span([labels[j] for j in used]):
            used.append(i)
    assert len(used) == length
    return used


def first_bits(mask, count):
    assert 0 <= count <= mask.bit_count()
    ans = 0
    for _ in range(count):
        ans |= mask & -mask
        mask &= mask-1
    return ans


@dataclass(frozen=True)
class Block:
    level: int           # inverse degree, at least 1 for bounds
    optimum: int         # one dual mask of minimum valuation
    fixed: int           # dual coordinates fixed in every optimum (possibly partial)
    top_free: int        # primal coordinates of a top monomial


class Measurement:
    def __init__(self, p, cols, t):
        self.old, self.cols, self.t = p, cols, t
        self.unpaired = [cols[a[0]] ^ cols[products[0]] ^ cols[y[-1]]
                         for a,b,products,z,y,gates in p.names]
        self.pivots = independent(self.unpaired,t)
        self.top = p.top(cols)

    def block(self, v, j):
        p, L = self.old, self.old.length
        a,b,products,z,y,gates = p.names[j]
        # Slice b[0]=1. H has a[0] unpaired, then only disjoint quadratics.
        read = lambda *names: parity(v & dot([self.cols[i] for i in names],
                                              (1<<len(names))-1))
        alpha = [parity(v & self.unpaired[j])] + [read(a[i],y[i-1]) for i in range(1,L)]
        beta = [0] + [read(b[i],gates[i]) for i in range(1,L)]
        gamma = [0] + [read(products[i],y[i]) for i in range(1,L)]
        level = max([1]+[i+1 for i in range(1,L) if gamma[i]^alpha[(i+1)%L]])
        assert (level==L) == bool(parity(v & self.top[j]))
        f = g = fixed = 0
        for i in range(L-1,0,-1):
            # Force the preceding unpaired linear coefficient to vanish
            # until a nonzero quadratic occurs, then keep every product.
            fi = alpha[(i+1)%L] if i+1>=level else 1^gamma[i]
            fixed |= 1<<i
            f |= fi<<i
            assert fi^gamma[i] == int(i+1<=level)
            if i+1>level:
                fixed |= 1<<(L+i-1)
                g |= beta[i]<<(L+i-1)
        if level==1:
            f |= alpha[1]
        offset = j*p.order
        free = 1 | (((1<<(level-1))-1)<<L)
        return Block(level,(f|g)<<offset,fixed<<offset,free<<offset)

    def optimum(self,v):
        p = self.old
        rows = [self.block(v,j) for j in range(p.blocks)]
        b = sum(2*p.length-x.level for x in rows)
        return b,rows

    def chosen(self, v, places):
        p,t,L,d = self.old,self.t,self.old.length,self.old.blocks
        val,rows = self.optimum(v)
        u = places+t-2
        q = max(1,val-u)
        hit = [i for i in range(d) if rows[i].level==L]
        high = lambda j: p.order*j+L-1
        if u>=d+t-1:
            # Keep the t pivot coordinates out of the unit checks.
            fixed = sum(x.fixed for x in rows) ^ sum(1<<high(j) for j in self.pivots)
            query = Query(first_bits(fixed,q-1),sum(x.optimum for x in rows))
            assert query.rank()==q
            return query,val-q-t+1
        if places==1:
            pool = [i for i in range(d) if i not in hit]
            take = [pool[x] for x in independent([self.top[j] for j in pool],t-1)]
            return Query(p.omitting(take)),0

        # Keep t independent columns with the requested dot product.
        need = [hit[x] for x in independent([self.top[j] for j in hit],t)]
        if u<=d:
            order = need + sorted((j for j in range(d) if j not in need),
                                  key=lambda j: -rows[j].level)
            take = order[:u]
            assert min(rows[j].level for j in take)>=2
            query = Query(p.all ^ sum(rows[j].top_free for j in take))
            assert query.rank()==p.M-sum(sorted((x.level for x in rows),reverse=True)[:u])
            return query,places-1

        # For the short transition keep one additional full block.
        j = next(i for i in hit if i not in need)
        b = rows[j]
        charge = 1+u-d
        local_rank = L-charge
        assert local_rank>=1
        fixed_on = b.optimum & b.fixed
        if fixed_on:
            preserved = fixed_on & -fixed_on
            unit = first_bits(b.fixed ^ preserved,local_rank-1)
            mixed = b.optimum
        else:
            unit = first_bits(b.fixed,local_rank)
            mixed = 0
        assert all(x.level>=2 for x in rows)
        mask = sum(x.top_free for i,x in enumerate(rows) if i!=j)
        mask |= ((1<<p.order)-1) << (j*p.order)
        query = Query((p.all ^ mask) | unit,mixed)
        assert query.rank()==q
        return query,places-1


def decode(reader, v, places, received):
    query, shift = reader.chosen(v,places)
    assert 0<=shift<places
    difference = received(query) - histogram(reader.old,reader.cols,query)[0]
    assert not difference % (1<<shift)
    return (difference>>shift)&1

def brute():
    rng = Random(11859)
    checks = 0
    for L,d in ((2,2),(3,2),(4,1)):
        for setting in (0,5):
            p = Old(L,d,3,setting)
            known = [p.complete(x,True) for x in range(1<<len(p.raw))]
            for _ in range(18):
                cols = [rng.randrange(8) for i in range(p.n+1)]
                req = Query(rng.randrange(1<<p.M),rng.randrange(1<<p.M))
                truth = Counter(dot(cols,2*w+1) for w,y in known
                                if not (y & req.zero) and not parity(y & req.mixed))
                assert truth == histogram(p,cols,req)
                checks += 1
    print("independent integer histograms", checks)


def all_one_row_counts(p, cols):
    import numpy as np
    # The switched slice is bijective in the actual residuals. Its address
    # increment over the true base is a sum of independent block increments.
    base = dot(cols,2*p.inverse(0)+1)
    dy = np.zeros(1, np.int32)
    for j in range(p.blocks):
        offsets = np.array([dot(cols,2*p.inverse(y<<(j*p.order))+1)^base
                            for y in range(1<<p.order)],np.int32)
        dy = (offsets[:,None]^dy).ravel()
    table = np.zeros((1<<p.M,32),np.int32)
    table[np.arange(1<<p.M),dy] = 1
    for i in range(p.M):
        step = table.reshape((-1,2,1<<i,32))
        lo, hi = step[:,0].copy(), step[:,1]
        step[:,0] = lo + hi
        step[:,1] = lo - hi
    assert np.all(table[0]==1<<(p.M-5))
    return (table + table[0])//2


def thresholds():
    import numpy as np
    p = Old(2,6,7,0)
    rng = Random(1928)
    raw = [rng.getrandbits(25) for i in range(p.n+1)]
    cols = list(map(physical.fold,raw))
    rank = Measurement(p,cols,5)
    shifts = all_one_row_counts(p,cols)
    # Compute every comparison for the full one-row table. Translation
    # of the address by dx preserves it iff all these differences vanish.
    powers = [0]*32
    for dx in range(1,32):
        change = shifts-shifts[:,np.arange(32)^dx]
        ored = int(np.bitwise_or.reduce(change.ravel()))
        assert ored
        powers[dx] = (ored&-ored).bit_length()
    # A difference with first nonzero bit at index 8 needs nine low bits.
    masks = {v:rank.optimum(v)[0]-4 for v in range(1,32)}
    for dx in range(1,32):
        assert powers[dx]==min(a for v,a in masks.items() if parity(v&dx))
    pass9 = [v for v in masks if masks[v]<=9]
    pass10 = [v for v in masks if masks[v]<=10]
    assert pass9==[2,9,29] and len(span(pass10))==32
    assert powers[9]==10
    print("unpaired, surviving masks at nine, first precision for all nonzero shifts",
          rank.unpaired,pass9,sorted(Counter(powers[1:]).items()))
    print("rows, address bins, active no-row count",*shifts.shape,shifts[0,0])
    chosen = [pass10[i] for i in independent(pass10,5)]
    a0 = dot(cols,2*p.inverse(0)+1)
    ans = []
    for setting in range(128):
        pp = Old(2,6,7,setting)
        true = dot(cols,2*pp.inverse(0)+1)
        def receive(query):
            assert query.rank()==1
            return histogram(pp,cols,query)[0] % (1<<10)
        bits = [decode(rank,v,10,receive) for v in chosen]
        found, = (z for z in range(32)
                  if [parity((z^a0)&v) for v in chosen]==bits)
        assert found==true
        ans.append(found)
    assert ans[34:36]==[31,22]
    print("one-row masks and recoveries",chosen,len(ans),ans[34:36])
    return raw


def growing():
    rng = Random(121987)
    d,t,s = 13,3,5
    for L in (9,14):
        ref = Old(L,d,s,0)
        while True:
            cols = [rng.randrange(1<<t) for _ in range(ref.n+1)]
            r = Measurement(ref,cols,t)
            if all(min(x.level for x in r.optimum(v)[1])>=2 and
                   len(span([b for b in r.top if parity(b&v)]))==1<<t and
                   sum(parity(b&v) for b in r.top)>t and
                   len(span([b for b in r.top if not parity(b&v)]))==1<<(t-1)
                   for v in range(1,1<<t)):
                break
        nonzero=False
        for setting in (19,1):
            alt=Old(L,d,s,setting)
            difference = dot(cols,2*ref.inverse(0)+1)^dot(cols,2*alt.inverse(0)+1)
            nonzero |= bool(difference)
            checks=0
            for v in range(1,1<<t):
                bound,_ = r.optimum(v)
                for places in sorted({1,2,3,d-t+1,d-t+2,d-t+3,d+1,d+2,
                                      bound-t,bound-t+1,bound-t+2}):
                    def receive(query):
                        return histogram(alt,cols,query)[0] % (1<<places)
                    assert decode(r,v,places,receive)==parity(difference&v)
                    checks+=1
            print("growing L, d, masks, address change, projections",L,d,(1<<t)-1,difference,checks)
        assert nonzero


def actual_pair(raw):
    from array import array
    pad=4096
    for setting in (34,35):
        p=Old(2,6,7,setting)
        w=p.inverse(0)
        val=[0]+[3*bit(w,i) for i in range(1,p.n+1)]
        def encode(seed,paired):
            return (),raw,val,[0]*len(val),p.rows
        with patch.object(physical,"encoding",encode), patch.object(physical,"PAIRS",()), \
             patch.object(physical,"PAD",pad):
            _,_,data,_ = physical.make(1878,False)
        late=physical.late
        with patch.object(late,"PAD",pad):
            f,start=late.circuit(400,source=lambda:data)
        n,C=f.full()
        names,rows=rename(n,C,Random(1878))
        first,second=(relabel(x,names) for x in f.pair(start))
        assert first!=second and satisfied(rows,first,second)
        address=data[2]
        mask=sum(1<<(abs(names[f.tags[i,i]])-1) for i in range(8)
                 if root_characters()>>i&1)
        answer=parity(mask & (first^second))
        fresh=[parity(root_characters() & late.chord(f.direct(
            f.raw(late.X[i%8] | ((i>>3)<<6)),positions=True))) for i in range(32)]
        assert answer==fresh[address] and sum(fresh)==16
        assert (address,answer)==((31,0) if setting==34 else (22,1))
        print("signed names, clauses, setting, address, separates, fresh",
              n,len(rows),setting,address,answer,sum(fresh))
        stream=array("i",(x for row in rows for x in row))
        if setting==34:
            earlier=stream
        else:
            assert len(earlier)==len(stream)
            changes=[(i,x,y) for i,(x,y) in enumerate(zip(earlier,stream)) if x!=y]
            assert len(changes)==1 and changes[0][1]==-changes[0][2]
            print("signed literal",changes[0])
        del C,names,rows,f,stream


if __name__=="__main__":
    brute()
    growing()
    readings = thresholds()
    if "--full" in argv:
        actual_pair(readings)
