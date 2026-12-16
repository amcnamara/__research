"""Transport the whole public bit, including dummy values, to an old proper formula.

The public chooser gets only n and the signed shuffled triples. The
reduction knows the map it used. Only the independent verifier enumerates
the old solutions. The seeded draws here are mathematical test fixtures.
"""

from collections import Counter
from itertools import combinations
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut, read_cut
from adding_binary_indicators_before_choosing_the_public_bit import (
    enrich, relabel, rename, shorten, simplify,
)
from forced_public_choices_in_two_activation_halves import ternary
from guarding_each_old_clause_against_a_certified_key import inputs
from guarding_two_constant_words_with_four_literal_clauses import Two, partitions
from recovering_a_witness_from_an_unsigned_public_duration import ok, product_gate


def small_fault(clauses, limit):
    for k in range(1,limit+1):
        for subset in combinations(clauses, k):
            if 2*len({abs(x) for c in subset for x in c}) < 5*k:
                return subset


def draw(n, tape, limit):
    """One bounded attempt. tape(k) supplies k fresh bits as an integer."""
    core = []
    for _ in range(64):
        keys = [tape(4*n.bit_length()) for _ in range(n)]
        if len(set(keys)) != n:
            return None
        order = sorted(range(n), key=keys.__getitem__)
        for start in range(0,n,4):
            core.append(tuple(i+1 if tape(1) else -i-1 for i in order[start:start+4]))
    if not small_fault(core,limit):
        return core


def from_guard(d,source,limit,tape,capped):
    """One transfer using a supplied clocked, normalized explicit proposer."""
    if d>3*len(source)+1:
        return Cut(tape(d),(),0)
    n = 4*((max(d,len(source))+3)//4)
    core = draw(n,tape,limit)
    if core is None:
        return Cut(tape(d),(),0)
    p = Port(d,source,n,core)
    cut = capped(p.n,p.rows)
    return pull(p.chart[1:],cut)


class Port:
    def __init__(self,d,source,n,core):
        assert 3 <= d <= n
        assert all(len(c) == len({abs(x) for x in c}) == 3 and
                   all(1 <= abs(x) <= d for x in c) for c in source)
        p = Two(n,core)
        self.d = d
        g = self.g = n+1
        offset = g-p.g
        # Drop the old front. Only positions 1..3 occur as spare names.
        def new(v):
            assert abs(v)<=3 or abs(v)>=p.g
            return v if abs(v)<=3 else v+(offset if v>0 else -offset)
        assert p.g == 3*n-1
        self.rows = [tuple(map(new,c)) for c in p.rows[5*(2*n-1):]]
        self.n = p.n+offset
        # 0 and 1 in the second slot mean literal complements, including pins.
        self.chart = [(0,0)]*(self.n+1)
        for i in range(1,d+1):
            self.chart[i]=(i,0)
        for arm in p.arms:
            for z in arm.z:
                self.chart[new(z)]=(0,1)
        for i in range(d+1,n+1):
            self.rows.extend(ternary((g,-i),self.n))
        self.copies = []
        for a,b,c in source:
            self.n += 1
            t = self.n
            self.rows.extend(product_gate(-t,-g,-c,t))
            self.rows.append((a,b,t))
            self.chart.append((abs(c),int(c<0)))
            self.copies.append(t)
        assert self.n == 1540*n+1+len(source)
        assert len(self.rows) == 5382*n + 2*(n-d)+6*len(source)

    def signed(self,rng,negative):
        columns,rows = rename(self.n,self.rows,rng)
        # Exercise a chosen sign of the one guard, after randomization.
        a = columns[self.g]
        if (a<0)!=negative:
            rows = [tuple(-x if abs(x)==abs(a) else x for x in c) for c in rows]
            columns[self.g] = -a
        signed = [None]*self.n
        for (i,b),v in zip(self.chart[1:],columns[1:],strict=True):
            signed[abs(v)-1]=i,b^(v<0)
        return columns, rows, signed


def image(chart,x):
    a = bytearray((len(chart)+7)//8)
    for j,(i,b) in enumerate(chart):
        v = (x>>(i-1)&1 if i else 0) ^ b
        a[j//8] |= v << (j%8)
    return int.from_bytes(a,"little")


def pull(chart,cut):
    """Normalize one deterministic return on the original full cube."""
    m = cut.linear.to_bytes((len(chart)+7)//8,"little")
    parity = offset = 0
    for j,(i,b) in enumerate(chart):
        if m[j//8]>>(j%8)&1:
            if i:
                parity ^= 1 << (i-1)
            offset ^= b
    positions = [chart[j] for j in cut.nonlinear]
    support = sorted({i for i,_ in positions if i})
    table = 0
    for v in range(1<<len(support)):
        inputs = sum((((v>>support.index(i)&1) if i else 0)^b)<<j
                     for j,(i,b) in enumerate(positions))
        table |= (offset ^ (cut.table>>inputs&1)) << v
    return Cut(parity,tuple(i-1 for i in support),table)


def try_split(n,rows):
    """Check two complete assignments. Never ask for a uniqueness proof."""
    binary, triples = shorten(rows)
    # Use the recovered binaries. A padding name can dominate raw counts.
    occ = Counter(abs(t) for c in binary for t in c)
    if not occ:
        return
    x = occ.most_common(1)[0][0]
    for v in sorted((x,-x),key=lambda u: -sum(-u in c for c in binary)):
        fixed, short = simplify(binary | triples,(v,))
        if fixed is None:
            continue
        extra = enrich(short)
        for j in sorted({abs(u) for c in extra for u in c}):
            words = []
            for bit in (j,-j):
                more,_ = simplify(extra,(bit,))
                if more is None or len(more)+len(fixed)!=n:
                    break
                w = sum(1<<(z-1) for z in fixed | more if z>0)
                if not ok(rows,w):
                    break
                words.append(w)
            if len(words)==2:
                assert words[0]!=words[1]
                return Cut(1<<(j-1),(),0),v


def signed_test(d,seed,core_n,core_seed,flip):
    rng = Random(seed)
    source = list(inputs(d))
    if flip:
        # Change the old solution pair, keeping the same conditional entry.
        _,source=rename(d,source,rng)
    core=partitions(core_n,core_seed)
    p=Port(d,source,core_n,core)
    assert small_fault(core,1) is None
    assert small_fault(core,2) is not None  # tiny examples outside expansion
    old=[v for v in range(1<<d) if ok(source,v)]
    assert len(old)==2
    raw = Counter(abs(t) for c in p.rows for t in c)
    assert raw.most_common(1)[0][0] == 1 and raw[1] > raw[p.g]
    total = 0
    for negative in (False,True):
        cols,rows,chart=p.signed(rng,negative)
        # The only call which selects the bit.
        report,lit=try_split(p.n,rows)
        assert lit == -cols[p.g]
        claimed=pull(chart,report)
        assert claimed(old[0])!=claimed(old[1])
        words = [image(chart,x) for x in range(1<<d)]
        assert [x for x,y in enumerate(words) if ok(rows,y)]==old
        assert report(words[old[0]])!=report(words[old[1]])
        # Include one correction addressing a copy, the same original
        # variable, a complemented guard or pin, and one other old variable.
        masks = [report]
        for _ in range(6):
            j = rng.choice(p.copies)
            i,_ = p.chart[j]
            locs = [j,i,p.g,1+i%d]
            masks.append(Cut(rng.getrandbits(p.n),
                             tuple(abs(cols[v])-1 for v in locs),
                             rng.getrandbits(16)))
        for out in masks:
            back=pull(chart,out)
            assert len(back.nonlinear)<=2
            extracted=read_cut(back,d,2)
            for x,y in enumerate(words):
                assert out(y)==back(x)==extracted(x)
                total+=1
        print(d,core_n,p.n,len(rows),"source pair",old,"guard",cols[p.g],
              "physical bit",report.linear.bit_length(),"old bit",claimed.linear.bit_length())
    print("raw pivot counts before relabeling, padding then guard",raw[1],raw[p.g])
    return total


def earlier(n,seed):
    """Repeat the permutation of the earlier failed binary test."""
    rng=Random(seed+5)
    p=Two(n,partitions(n,seed))
    for _ in range(2):
        _,width=p.active(rng)
        for _ in range(3):
            for _ in range(width+1):
                rng.getrandbits(1)
            rng.randrange(1,(1<<n)-1)
    columns,rows=rename(p.n,p.rows,rng)
    cut,lit=try_split(p.n,rows)
    assert lit==-columns[p.g]
    x,y=[relabel(p.genuine(i),columns) for i in (0,1)]
    assert cut(x)!=cut(y)
    print("earlier failure", p.n,lit,cut.linear.bit_length())


if __name__ == "__main__":
    for size,seed in ((8,81),(12,104),(16,91)):
        earlier(size,seed)
    print("dummy checks",sum(signed_test(*cfg) for cfg in (
        (4,821,8,81,False),(6,1,12,104,True),(7,20,16,91,True))))
    # Exercise the wrapper and its declined draws. For this tiny fixture
    # limit one is below that needed by the asymptotic error estimate.
    src = list(inputs(4))
    sample = draw(8,Random(1).getrandbits,1)
    assert not any(ok(sample,w) for w in range(256))
    for seed,limit in ((1,1),(1,2)):
        calls = []
        def supplied(size, rows):
            calls.append(size)
            return try_split(size, rows)[0]
        cut = from_guard(4,src,limit,Random(seed).getrandbits,supplied)
        assert calls == ([12329] if limit==1 else [])
        if calls:
            assert cut(0) != cut(15)
    assert draw(8,lambda k: 0,1) is None
    print("one accepted, one short expansion rejection, one tie rejection")
