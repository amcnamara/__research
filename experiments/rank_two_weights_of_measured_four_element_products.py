"""Evaluate the corrected one-plane-per-site parity at given rank-two weights."""
from functools import reduce
from itertools import combinations
from operator import xor

from artin_schreier_interfaces import Field
from one_observation_on_coupled_binary_pairs import oriented_rank
from semilinear_shift_grouping import bits
from terminal_pfaffian_minors import mul

F = Field(2)


def plane(s,t):
    if s==4:
        return tuple(t | x<<2 for x in range(4))
    return tuple(x | (t^mul(s,x))<<2 for x in range(4))


LINES = tuple(plane(s,t) for s in range(5) for t in range(4))


def incidence(weights,z):
    return reduce(xor,(w for w,L in zip(weights,LINES,strict=True) if z in L),0)


def graph(z):
    return z ^ (mul(z&3,z>>2)<<4)


def options(table):
    """Returns the affine offset and ordered pair of binary derivative columns."""
    result = []
    for L in LINES:
        a,b,c,d = (table[z] for z in L)
        if a^b^c^d:
            raise ValueError("nonaffine plane image")
        result.append((a,a^b,a^c))
    return tuple(result)


GRAPH = options(tuple(map(graph,range(16))))


def wedge_matrix(d,entries,weights):
    W = [[0]*d for _ in range(d)]
    for (_,u,v),w in zip(entries,weights,strict=True):
        if w:
            for i in bits(u):
                for j in bits(v):
                    W[i][j] ^= w
                    W[j][i] ^= w
    return W


def factor(W):
    d = len(W)
    for i,j in combinations(range(d),2):
        if W[i][j]:
            inverse = mul(W[i][j],W[i][j])
            a = W[i][:]
            b = [mul(x,inverse) for x in W[j]]
            if any(mul(a[p],b[q])^mul(b[p],a[q])^W[p][q]
                   for p,q in combinations(range(d),2)):
                raise ValueError("alternating rank exceeds two")
            return [a,b]
    return [[0]*d,[0]*d]


def weights(branch,a,b,c=0):
    """0..4 for a parallel class; 5,6 for the two conjugate affine classes."""
    w = [0]*20
    if branch in range(5):
        for t in range(4):
            w[4*branch+t] = 1 ^ mul(t^a,mul(t,t)^b)
    elif branch in (5,6):
        for t in range(4):
            v = t if branch==5 else mul(t,t)
            w[16+t] = a^mul(b,v)
            w[t] = mul(c,v)
    else:
        raise ValueError("unknown component")
    return tuple(w)


def evaluated(tables,target,coefficients):
    """Evaluate over GF(4). The argument for larger scalar fields uses the same determinants."""
    d = 2*len(tables)+1
    if target < 0 or target >= 1<<d:
        raise ValueError("target out of range")
    ones = (1<<d)-1
    choices,compressed = [],[]
    for table,w in zip(tables,coefficients,strict=True):
        if (len(w)!=20 or len(table)!=16 or any(a not in range(4) for a in w)
                or any(s<0 or s>ones for s in table)):
            raise ValueError("expected 20 field weights and 16 output columns of height 2n+1")
        factor(wedge_matrix(6,GRAPH,w))
        entries = options(table)
        choices.append(entries)
        compressed.append(factor(wedge_matrix(d,entries,w)))

    def col(y):
        return [(y>>i)&1 for i in range(d)]

    def det(columns):
        assert len(columns)==d
        *_,pivots,scale = oriented_rank(columns,d,F,mul)
        return scale if len(pivots)==d else 0

    base = sum(compressed,[])
    total = det(base+[col(ones^target)])
    offsets = repeated = 0
    for k,(entries,w) in enumerate(zip(choices,coefficients,strict=True)):
        rest = base[:2*k]+base[2*k+2:]
        for (offset,u,v),alpha in zip(entries,w,strict=True):
            if not alpha:
                continue
            if offset:
                offsets ^= mul(alpha,det(rest+[col(u),col(v),col(offset)]))
            for repeat,other in ((u,v),(v,u)):
                for i,j in combinations(bits(repeat),2):
                    repeated ^= mul(alpha,det(rest+[col(other),col(1<<i),col(1<<j)]))
    return total,offsets,repeated
