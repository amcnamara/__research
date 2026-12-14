"""Recover the fixed-body selector header, including the active marker rail.

With no live query, an omitted marker uses the even representative. The true
unpinned diagonal is required. Surplus copies are zeroed in place on a copy.
"""
from collections import Counter
from typing import NamedTuple

from both_demand_kernels_without_color_or_link_indices import normalized, observed as direct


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


def observed(forms,marker=None,*,joiner=None,stats=None):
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


def read(rows,rhs,marker,budget):
    """Same ordered public entrance and prescribed modulus as the direct test."""
    data = normalized(rows,rhs,marker,budget)
    return None if data is None else observed(*data)
