"""Matching boundary counts from one measured file of noisy parity examples."""

from fractions import Fraction as F
from itertools import product
from nonzero_multiplicity_on_the_hidden_matching_boundary import parity


def pad(n, u, label, tail):
    """The new secret has n high ones. Low bits carry the original example."""
    return u | (tail<<n), label ^ (tail.bit_count()&1)


def translate(record, v):
    y, label = record
    return y^v if label==0 else None


def translate_and_pin(record, v, S, off):
    """Return None to request another example. The zero is assigned to the default."""
    x = translate(record,v)
    if x is None:
        return None
    if x:
        return 1+2*x if x in S else None
    return 0 if off else None


def collapse(port):
    return port>>1


def measured_label(x, position, sign):
    low = (1<<position)-1
    return (x&low) | ((x>>(position+1))<<position), sign^((x>>position)&1)


def rounded_cell(size, contains_zero, hits, votes):
    """Recover one cell from its empirical fraction of zero labels.
    The three population levels are 1/3, 1/2 and 2/3.
    """
    if not size:
        return 0
    if not hits:
        # Public fallback needed to define a total Boolean circuit.
        return size-int(contains_zero)
    extra = (0 if 12*votes<=5*hits else size if 12*votes>=7*hits else size//2)
    return size-int(contains_zero)+extra


def reduce_pins(m, pins):
    """Return a triangular system, or None for inconsistent equations."""
    pivots = {}
    for row, b in pins:
        if not (0<=row<1<<m and b in (0,1)):
            raise ValueError("invalid pin")
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j]=(row,b)
                break
            u,z = pivots[j]
            row,b = row^u,b^z
        if not row and b:
            return None
    return tuple(pivots.values())


def read_cell(m, pins, v, file):
    rows = reduce_pins(m,pins)
    if rows is None:
        return 0
    hits = votes = 0
    for y,label in file:
        if all(parity(y^v,mask)==bit for mask,bit in rows):
            hits+=1
            votes+=label==0
    return rounded_cell(1<<(m-len(rows)),not any(b for _,b in rows),hits,votes)


def query(m, pins, v, file, extra, flip, off):
    """The default contributes one in its publicly specified bin, or none."""
    return tuple(read_cell(m,tuple(pins)+((extra,b^flip),),v,file)+int(b==off)
                 for b in (0,1))


def count_law(m, a, d, S, l, flip, off):
    return tuple(sum(1+int(parity(x,a)==d)-int(x==0)
                     for x in S if parity(x,l)==b^flip) + int(b==off)
                 for b in (0,1))


def padded_population(n, secret):
    for u, tail, noise in product(range(1<<n),range(1<<n),(0,0,1)):
        yield pad(n,u,parity(u,secret)^noise,tail)


def normalize(c):
    if not c:
        return {-1:F(1)}
    return {x:F(w,c.total()) for x,w in c.items() if w}
