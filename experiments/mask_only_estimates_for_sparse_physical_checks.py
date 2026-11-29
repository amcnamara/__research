"""Read a calibrated numerical candidate for a sparse hidden-word checksum on the original CNF."""

from fractions import Fraction as F
from math import comb

from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY, CHILD_SHARE, GAP


def blind_success(support):
    if type(support) is not int or support < 0:
        raise ValueError("nonnegative support size required")
    return F(1, 3) + F(1 if support % 2 else 2, 3*(1 << support))


def modal_residue(support, negative, offset):
    return (offset-negative+support//2) % 3


def pinned_success(names, support, known):
    if not 0 <= support <= names or not 0 <= known <= names:
        raise ValueError("invalid sampling or pin count")
    return sum((F(comb(known,j)*comb(names-known,support-j),comb(names,support))*blind_success(support-j)
                for j in range(max(0,support-(names-known)),min(known,support)+1)),F(0))


def pack_mask(coefficients, offset, known=0):
    """Six bits of public residue data, plus two bits for each of up to three designated zero sites."""
    if not 0 <= known <= min(3,len(coefficients)) or offset not in (0,1,2):
        raise ValueError("invalid public mask")
    if any(c not in (0,1,2) for c in coefficients):
        raise ValueError("invalid coefficient")
    support = sum(c!=0 for c in coefficients)
    negative = sum(c==2 for c in coefficients)
    tag = offset + 3*((negative%3)+3*(support%6))
    for j,c in enumerate(coefficients[:known]):
        tag |= c << (6+2*j)
    return tag


def mask_mode(tag, known=0):
    residue = tag & 63
    offset,negative,support = residue%3,(residue//3)%3,residue//9
    if support >= 6 or known not in range(4):
        raise ValueError("invalid mask header")
    for j in range(known):
        c = (tag >> (6+2*j)) & 3
        if c == 3:
            raise ValueError("invalid public pinned coefficient")
        support -= (c!=0)
        negative -= (c==2)
    return modal_residue(support,negative,offset)


def tag_rows(native, tag, known=0):
    """Write public bits using only literal order. The microscopic energy of every assignment is preserved."""
    bits = 6+2*known
    if known not in range(4) or not 0 <= tag < 1 << bits:
        raise ValueError("invalid tag or pin count")
    repeats = 2*(native.rows >> 32)+1
    if bits*repeats > native.rows//native.block_size:
        raise ValueError("insufficient private blocks")
    def read(row):
        original = native.row(row)
        block,pos = divmod(row,native.block_size)
        if pos!=2 or block>=bits*repeats:
            return original
        a,b,c = original
        ascending = (tag >> (block//repeats)) & 1
        return original if (abs(a)<abs(b))==ascending else (b,a,c)
    return native.rows, read


def printer_width(rows, read):
    repeats = 2*(rows >> 32)+1
    if (repeats-1)*475+6 >= rows:
        raise ValueError("invalid native list length")
    votes = sum(read(475*i+5)[2] == read(475*i+6)[2] for i in range(repeats))
    return 19 if 2*votes>repeats else 25


def read_mask(rows, read, width, known=0):
    repeats = 2*(rows >> 32)+1
    value = 0
    for j in range(6+2*known):
        yes = 0
        for t in range(repeats):
            a,b,_ = read((j*repeats+t)*width+2)
            yes += abs(a)<abs(b)
        value |= (int(2*yes>repeats) << j)
    return value


def native_counts(rows, read, width):
    """Two literal signs per possible gate suffice, including when the edit pattern moves a boundary."""
    groups = rows//(16*width)
    gates = positives = 0
    for start in range(0,groups-121,124):
        # A genuine gate always has rhs=1 at the second crossing's address zero.
        gates += read(16*(start+121)*width)[2]>0
        # The first crossing has rhs=1 at even address three precisely for an inverter.
        positives += read((16*(start+120)+4)*width)[2]>0
    return gates,positives


def digit_intervals(rows, gates, positives):
    """Weight 31:97. The body size is inferred within the cost of its few connector clauses."""
    damage = rows >> 32
    scale = F(gates-positives,2)
    if scale<=0:
        raise ValueError("the received list has no certified positive old size")
    base = 4*gates
    intervals = []
    for share in (F(0),CHILD_SHARE,F(1)):
        lower = 2*share*GAP*F(256,257)
        upper = share/4 + 2*(1+share/6)/369 + F(1,1 << 65)
        lo = (base+lower*scale - F(41,8)*damage)/rows
        hi = (base+upper*scale + F(45,4)*damage)/rows
        if hi-lo >= 2*ACCURACY or (intervals and lo-intervals[-1][1] <= ACCURACY):
            raise ValueError("numeric inventory falls outside the registered separation")
        intervals.append((lo,hi))
    return tuple(intervals)


def predict_received(rows, read, known=0):
    """From actual signed clauses to one rational estimate. The two printers share this entry point."""
    width = printer_width(rows,read)
    tag = read_mask(rows,read,width,known)
    counts = native_counts(rows,read,width)
    lo,hi = digit_intervals(rows,*counts)[mask_mode(tag,known)]
    return (lo+hi)/2
