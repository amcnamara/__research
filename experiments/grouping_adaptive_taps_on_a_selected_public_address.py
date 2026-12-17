"""Adaptive physical taps in the two-row comparison.

With --print also materialize and verify both signed words. The hidden
wire chart is used on the generating side. No statistical extrapolation.
"""
from collections import Counter
from fractions import Fraction as Fr
from random import Random
from sys import argv
from unittest.mock import patch

from sorting_indices_on_both_sides_of_a_planted_sign import (
    actual, admissible, bit, folded, high, project, signed_pair, signs, tap)


def move(t):
    # Original groups i of six bits -> six groups j of two cells.
    low = t & ((1<<52)-1)
    return low | sum((t>>(52+6*i+j)&1)<<(52+2*j+i)
                     for i in range(2) for j in range(6))


def activate(x,y):
    word,clauses = actual(x,y)
    new = move(word)
    rows = [(move(s),move(f)) for s,f in clauses]
    assert all(new&s!=f for s,f in rows)
    return new,rows


def candidate(form,old,slot):
    w = (old<<1)|1
    return [bit(w&r) for r in form[slot]]


def prescription(x,y):
    # All choices are determined by 8 pins. In the experiment these
    # pin values are read, with the public chart given to the reader.
    a = x & 31
    slot = (a^y)%4
    share = (a+3*y)%5
    last = (3*a+7*y+1)%12
    old = (a+5*y+1)%14
    partial = (a^y)%5
    late = (a+y+3)%8
    return slot,share,last,old,partial,late


def parity(x,y):
    # Opposite degrees for the two coefficients of the output mask.
    lo = (x&1)*high(y)
    hi = (y&1)*high(x)
    return 1|(lo<<3)|(hi<<4)


def corr(b0,b1,b2,b3):
    return ((b0&b1)^b2)&b3


def circuit(x,y,rows,p,code):
    # Direct evaluation, including the replacement of one untapped
    # chain answer on each active row before summing its shares.
    slot,share,last,oldbit,part,late = code
    g = high(y)
    u = sum(high(x>>(3*j))<<j for j in range(12))
    old = x|(y<<36)|(u<<39)|(g<<51)|((u&(4032 if g else 63))<<52)
    old = move(old)
    raw = candidate(rows,old,slot)
    reserved = int(share==0)
    assert reserved!=share
    raw[reserved] ^= bit(sum(a<<i for i,a in enumerate(raw))) ^ (p>>slot&1)
    first = 1+2*old
    index = (52+oldbit) if oldbit<12 else (0 if oldbit==12 else 38)
    b0 = (old>>index)&1
    b1 = bit(rows[slot][share] & first & ((1<<(54+last))-1))
    b2 = sum(raw[:part+1])&1
    return (b0,b1,b2),u>>(6*g)&63,g,project(folded(rows),first)


def at(r,g):
    return sum((r>>(53+2*j+g)&1)<<j for j in range(6))


def group(x,y,rows,p,code):
    # Each pattern has a descriptor independent of v once the number
    # of included positions, or presence of the old term, is fixed.
    slot,share,last,oldbit,part,late = code
    g = high(y)
    reserved = int(share==0)
    index = oldbit//2 if oldbit<12 and oldbit%2==g else -1
    count = last//2+int(g<=last%2)
    L = (1<<(part+1))-1
    change = L>>reserved&1
    L ^= 31*change
    assert (L>>reserved)&1==0
    # For given y, these three descriptors determine all cross terms.
    desc = (slot,share,reserved,index,count,L)
    local = [int(oldbit==12)*(x&1)^int(oldbit==13)*(y>>2&1),
             0,change*(p>>slot&1)]
    G = [1<<index if index>=0 else 0,
         at(rows[slot][share],g)&((1<<count)-1),0]
    for s in range(5):
        if (L>>s)&1:
            G[2] ^= at(rows[slot][s],g)
    return desc,local,G


def average(change):
    return [sum(signs((h & w)^corr(w&1,w>>1&1,w>>2&1,change))
                for w in range(8)) for h in range(8)]


def one(x,y,rows,states,patterns):
    code = prescription(x,y)
    mask = parity(x,y)
    result = []
    hit_count = 0
    for p,(a,b,ok) in enumerate(states):
        bits,u,g,addr = circuit(x,y,rows,p,code)
        assert addr<16
        pat,local,G = group(x,y,rows,p,code)
        patterns.add(pat)
        assert tuple(local[z]^bit(u&G[z]) for z in range(3))==bits
        j = code[-1]
        table_sign = corr(*bits,a>>j&1)^corr(*bits,b>>j&1)
        if p==addr:
            hit_count = table_sign
        raw = signs(table_sign)
        lifted = sum(coef*signs(sum((local[t]^bit(u&G[t]))<<t for t in range(3))&h)
                     for h,coef in enumerate(average((a^b)>>j&1)))
        assert lifted==8*raw
        result.append(int(ok)*raw*signs(mask&(a^b)))
    # Difference of actual score and all sixteen substituted scores.
    delta = 16*result[addr]-sum(result)
    via = 0
    for h in range(1,16):
        via += signs(addr&h)*sum(signs(p&h)*a for p,a in enumerate(result))
    assert delta==via
    return delta,hit_count,result[addr]


def false_tap():
    # First take four of five final answers and one character.
    # Taking the last as well cancels the character identically.
    valid = invalid = 0
    for x in range(64):
        for earlier in range(64):
            total = x^earlier
            valid += int(total==earlier)
            invalid += int(total==earlier^x)
    assert (valid,invalid)==(64,4096)
    print("zero residual fraction with reserved share, without",
          Fr(valid,4096),Fr(invalid,4096))

def packed(values):
    return sum(a<<i for i,a in enumerate(values))


def inspect(x,y,rows,F,P,words):
    # Cross-check the actual four signed positions and the parity.
    slot,share,last,oldbit,part,late = code = prescription(x,y)
    first = 9+tap.B
    end = first+64+4+330*slot
    names = [first+((52+oldbit) if oldbit<12 else (0 if oldbit==12 else 38)),
             end+65*share+54+last, end+325+part+1, F.tags[late,late]]
    mask = [F.tags[i,i] for i in range(8) if parity(x,y)>>i&1]
    old = activate(x,y)[0]
    addr = project(folded(rows),2*old+1)
    expected,_,_,_ = circuit(x,y,rows,addr,code)
    score = 0
    for w in words:
        def read(i):
            t = P[i]
            return ((w>>(abs(t)-1))&1)^int(t<0)
        a = tuple(map(read,names))
        assert a[:3]==expected
        score ^= corr(*a) ^ (sum(map(read,mask))&1)
    print("signed taps, old readings, score",[P[i] for i in names],expected,signs(score))
    return signs(score)


def main():
    x0,y0 = 0xF23BE7815,5
    old,clauses = activate(x0,y0)
    seed = Random(827)
    rows = [[seed.getrandbits(12)<<53 for _ in range(5)]
            for _ in range(4)]+[[0]*5]
    addr = project(folded(rows),1+2*old)
    saved = {}

    def capture(fun,key):
        def call(*args,**kwargs):
            result = fun(*args,**kwargs)
            if key=="words":
                saved.setdefault(key,[]).append(result)
            else:
                saved[key]=result[0]
            return result
        return call

    class SkipLateExpansion(Exception):
        pass

    def skip(*args):
        raise SkipLateExpansion()

    full_method = tap.Protected.full if "--print" in argv else skip
    with patch.object(tap,"build",capture(tap.build,"builder")), \
         patch.object(tap,"generator",admissible), \
         patch.object(tap,"rename",capture(tap.rename,"perm")), \
         patch.object(tap,"relabel",capture(tap.relabel,"words")), \
         patch.object(tap.Protected,"full",full_method):
        try:
            signed_pair(clauses,64,old,rows,addr)
        except SkipLateExpansion:
            assert "--print" not in argv
    F = saved["builder"]
    states = []
    for p in range(16):
        raw = F.raw(tap.X[p&7] | ((p>>3)<<6))
        s,t,r = F.direct(raw)
        assert r==4
        a,b = packed(s),packed(t)
        ok = len(set(F.direct(raw,positions=True)))==r
        assert ok == ((a^b).bit_count()==r)
        states.append((a,b,ok))
    print("active addresses and distinct-hit count",addr,sum(t[2] for t in states))
    patterns = set()
    delta = changes = 0
    codes = Counter()
    for u,v in product_pin_values(x0):
        result,active,_ = one(u,v,rows,states,patterns)
        delta += result
        changes += active
        codes[prescription(u,v)] += 1
    print("codes, patterns, changes, signed excess",len(codes),len(patterns),changes,
          Fr(delta,16*sum(codes.values())))
    if "--print" in argv:
        _,hit,score = one(x0,y0,rows,states,patterns)
        assert hit
        assert inspect(x0,y0,rows,F,saved["perm"],saved["words"])==score
    false_tap()


def product_pin_values(x0):
    for z in range(512):
        for y in range(8):
            yield x0^z,y


if __name__=="__main__":
    main()
