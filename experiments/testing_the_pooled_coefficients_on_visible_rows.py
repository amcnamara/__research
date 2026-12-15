"""Transposed coefficient check on a dependent plane; no row-space sampler here."""
from collections import Counter
from fractions import Fraction as F
from functools import cache, reduce
from itertools import product
from operator import xor

W = (0,3,5,6)


def join(xs, a):
    return reduce(xor, (x for j,x in enumerate(xs) if a>>j&1), 0)


def span(xs):
    return frozenset(join(xs,a) for a in range(1 << len(xs)))


@cache
def spaces(n, r):
    # Choose a normalized basis by lexicographic minimum among all frames.
    cells = {}
    for c in product(range(1,1<<n),repeat=r):
        if any(x.bit_count()%2 for x in c[1:]):
            continue
        u = span(c)
        if len(u) == 1<<r:
            cells.setdefault(u,c)
    return list(cells.values())


@cache
def frame_sum(m, r, t):
    # Inclusion-exclusion in the kernel of the frame. A d-space containing
    # the row span of the tested frequency has 2^(m*(r-d)) compatible maps.
    total = 0
    for d in range(t, r+1):
        mu = (-1)**d * (1<<(d*(d-1)//2))
        mult = len(spaces(r-t,d-t))
        total += mu * mult * (1<<(m*(r-d)))
    return total


def directions():
    mass = Counter()
    for T in range(1,16):
        k = T.bit_count()
        for J in range(1,16):
            if J&~T or not J.bit_count()%2:
                continue
            # Eliminate the last selected coordinate.
            rest = tuple(x for i,x in enumerate(W) if T>>i&1 and i!=J.bit_length()-1)
            for r in range(k):
                bases = spaces(k-1,r)
                for c in bases:
                    w = int(bool(r) and c[0].bit_count()%2)
                    raw = tuple(join(rest,h) for h in c)
                    mass[k,r,w,J,raw] += F(1,(1<<(k-1))*len(bases))
    assert sum(mass.values()) == 32
    return mass


def shifted(key):
    k,r,w,J,raw = key
    return k,r,0,J,tuple(x^(join(W,J) if w and j==0 else 0) for j,x in enumerate(raw))


def shorter():
    # Only for this plane. Three surviving points already imply the fourth.
    flat = Counter()
    for T in range(1,16):
        for J in range(1,16):
            if J&~T or not J.bit_count()%2:
                continue
            if T == 15:
                # Choose a triple including J. Subtract the original fourth-order term.
                T0 = 15 ^ ((15-J)&(J-15))
                flat[T0,J] -= F(1,8)
            else:
                flat[T,J] += F(1,1 << (T.bit_count()-1))
    assert min(flat.values())>0
    freq = Counter()
    for (T,J),cost in flat.items():
        k = T.bit_count()
        anchor = join(W,J)
        rest = tuple(x^anchor for i,x in enumerate(W) if T>>i&1 and i!=J.bit_length()-1)
        for r in range(k):
            bases = spaces(k-1,r)
            for c in bases:
                raw = tuple(join(rest,h) for h in c)
                freq[k,r,0,J,raw] += cost/len(bases)
    assert sum(freq.values()) == 25
    return freq


def history(rows, freq):
    m = len(rows)
    addresses = [x>>1 for x in rows]
    constants = [x&1 for x in rows]
    projected = [sum(((a&x).bit_count()%2 ^ b)<<i for i,(a,b)
                 in enumerate(zip(addresses,constants))) for x in range(8)]
    cells = {}
    for k,r,w,J,raw in freq:
        mat = tuple(sum(((x&a).bit_count()%2)<<i for i,x in enumerate(raw))
                    ^ (b*w) for a,b in zip(addresses,constants))
        rank = len(span(tuple(sum((x>>l&1)<<i for i,x in enumerate(mat))
                               for l in range(r)))).bit_length()-1
        numerator = frame_sum(m,r,rank)*len(spaces(k-1,r))*(-1)**(k+1)
        cells[k,r,w,J,raw] = F(numerator if not projected[join(W,J)] else 0,
                              1 << (m*(k-1)))
    return cells, sum(1<<i for i,x in enumerate(W) if not projected[x])


def check():
    freq = directions()
    short = shorter()
    new = {shifted(key) for key in freq}
    drops = [(key, shifted(key)) for key in freq
             if len(span(key[-1])) > len(span(shifted(key)[-1]))]
    assert len(drops)==18
    print("shifted directions",len(new),"rank drops",len(drops),"example",drops[0])
    print("plane only",len(short),"weight",sum(short.values()))
    masses = Counter()
    neg = Counter()
    fields = 0
    for m in range(8):
        for case in range(6):
            active = ((),(0,),(1,),(3,),(6,10),(6,6,3,7,11,13,5))[case]
            rows = (active+(0,)*m)[:m]
            inactive = tuple((11*case+i+m)%16 for i in range(7-m))
            cell, live = history(rows, set(freq)|new|set(short))
            assert all(cell[key] == cell[shifted(key)] for key in freq)
            direct = Counter()
            for key,a in short.items():
                direct[key[3]] += a*cell[key]
            column = Counter()
            bad = Counter()
            for key,y in cell.items():
                k,r,w,J,raw = key
                column[J] += freq[key]*y
                bad[J] += freq[key]*y*len(spaces(k-1,r))
            for h,z in product(range(16), range(2)):
                # h indexes the four tag signs. They are jointly uniform.
                target = int(bool(live)) * ((not h&live) - (not ~h&live))
                bit = (sum((i+1)*a for i,a in enumerate(rows+inactive))+h+z+case)%3==1
                s = 1-2*(bit^z)
                rate = s*target
                def val(c):
                    return sum(y*(-1)**((j&h).bit_count()) for j,y in c.items())
                assert s*val(column)==s*val(direct)==rate
                neg[m] += s*val(bad)!=rate
                masses[m] += rate
                fields += 1
    gone = sum(any(x==0 for x in raw) for k,r,w,J,raw in freq)
    print("keys",len(freq),"zero raw",gone,"weight",sum(freq.values()),"cells",fields)
    print("wrong when spaces summed",sorted(neg.items()),"signed totals",sorted(masses.items()))
    assert gone==54 and sum(neg.values())==664


if __name__ == "__main__":
    check()
