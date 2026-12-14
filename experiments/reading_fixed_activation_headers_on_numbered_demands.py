"""Recover the fixed-body selector header, including the active marker rail.

With no live query, an omitted marker uses the even representative. The true
unpinned diagonal is required. Surplus copies are zeroed in place on a copy.
"""
from collections import Counter
from itertools import combinations_with_replacement, islice
from typing import NamedTuple

from both_demand_kernels_without_color_or_link_indices import observed as direct
from global_moment_test_for_a_prescribed_cubic_syndrome import extend_binary
from named_direction_check_on_the_prescribed_matrix import dimensions
from one_diagonal_for_a_hidden_binary_modulus import diagonal_locations, unit_rows
from read_one_integer_from_numbered_syndrome_rows import affine, indices, inverse, moduli, xor


class Header(NamedTuple):
    event: int
    copies: int
    variables: int
    query: bool


def locate(h,marker=None):
    candidates = [x for x,n in h.items()
                  if x>=2 and not (x&1) and n>=8 and not (n&1) and h.get(x^1)==n]
    if len(candidates)!=1:
        raise ValueError("missing or ambiguous selector")
    event, = candidates
    if marker is not None:
        if (marker&-2)!=event:
            raise ValueError("the named marker disagrees with the selector")
        event = marker
    n = h[event]
    live = n%4==2
    size = (n-4-6*int(live))//4
    if size<1:
        raise ValueError("empty selector header")
    return Header(event,n,size,live)


def condition(forms,cell,marker=None,*,passes=2):
    """Restrict pair rows at constant diagonals, without choosing a marker bit."""
    basis = {}
    seen = set()
    def reduce(v):
        out = 0
        while v>1:
            k = v.bit_length()
            if k in basis:
                v ^= basis[k]
            else:
                bit = 1<<(k-1)
                out |= bit
                v ^= bit
        return out|v
    for _ in range(passes):
        pending = [i for i,b in enumerate(forms) if b<=1 and i not in seen]
        if not pending:
            break
        for i in pending:
            seen.add(i)
            if not extend_binary(basis,(cell(i,j)^(v if forms[i] else 0)
                                        for j,v in enumerate(forms))):
                raise ValueError("inconsistent pair slices")
        forms = [reduce(v) for v in forms]
    return forms,None if marker is None else reduce(marker)


def observed(forms,marker=None,*,joiner=None,stats=None):
    """Use pair-conditioned forms. A bare scalar list can lack required aliases."""
    header = locate(Counter(forms),marker)
    if stats is None:
        stats = {}
    x = header.event&-2
    used = [0,0]
    def keep(f):
        if (f&-2)==x:
            used[f&1] += 1
            if used[f&1]>4:
                return 0
        return f
    reports = direct([keep(f) for f in forms],header.event,
                     joiner=joiner,stats=stats,direct=True)
    shifts = stats[5]["marker_shifts"]
    if len(shifts)!=int(header.query):
        raise ValueError("wrong number of live query shifts")
    if header.query:
        positive = shifts[0]^1
        if (positive&-2)!=x:
            raise ValueError("different marker")
        stats["source_marker"] = positive
        if marker is None and header.event!=positive:
            header = header._replace(event=positive)
            reports = reports[::-1]
    return header,reports


def pairs(space,spec,f,length):
    """Use only an independent square of repeated-index entries, folded by symmetry."""
    q,copies,_ = spec
    m = q.bit_length()-1
    back = [tuple(indices(x)) for x in inverse(unit_rows(q,f,length),length)]
    used = sorted({j for row in back for j in row})
    assert len(used)==length
    first = list(islice(diagonal_locations(*spec),used[-1]+1))
    def code(i):
        return (i//m)*q+(1<<(i%m))
    # First two equal rows remove every triple with distinct initial labels.
    a = {}
    for i,j in combinations_with_replacement(used,2):
        pos = first[i]+3*copies*(code(j)-code(i))
        v = space[pos]
        if any(space[pos+3*k]!=v for k in range(1,copies)):
            raise ValueError("inconsistent affine repetition")
        a[i,j] = a[j,i] = v
    def cell(x,y):
        return xor(a[i,j] for i in back[x] for j in back[y])
    return [cell(i,i) for i in range(length)],cell


def read(rows,rhs,marker,budget):
    """Read the ordered public print, including the anonymous pair forms."""
    from operator import index
    marker,budget = index(marker),index(budget)
    n = len(rhs)
    if n!=len(rows) or n!=8*budget or any(x not in (0,1) for x in rhs):
        return None
    rows = [tuple(map(index,r)) for r in rows]
    if any(len(set(r))!=3 or any(x<0 or x>=n for x in r) for r in rows):
        return None
    spec = dimensions(rows,marker,n)
    if spec is None or spec[0]<64:
        return None
    space = affine(rows,bytes(map(int,rhs)))
    if space is None:
        return None
    q = spec[0]
    return observed(*condition(*pairs(space,spec,next(moduli(q)),q//64),space[marker]))
