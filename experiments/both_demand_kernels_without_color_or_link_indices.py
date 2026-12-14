"""Recover both printed affine row spaces on actual numbered diagonal labels.

Input to observed(): a list of unpinned normalized forms and the marker form.
The public read() entry obtains these by inverting only the ordered unit rows.
Use on Dense, including repeated, absent or opposite columns. For direct
AffinePrint use direct=True, preserving the independent pool orientations.
"""
from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx

from counting_mixed_charge_degrees_on_affine_diagonals import splits, unmated
from hidden_charge_groups_from_repeated_plane_records import splits as join
from named_direction_check_on_the_prescribed_matrix import dimensions
from one_diagonal_for_a_hidden_binary_modulus import diagonal, recover as inverse
from read_one_integer_from_numbered_syndrome_rows import affine, moduli
from relative_indexing_of_numbered_common_zero_kernels import align
from shared_integer_from_numbered_cubic_tables import Space
from ternary_conservation_from_untyped_diagonal_planes import (
    controls, numbered, recover as three)
from two_common_kernels_on_the_numbered_cubic_syndrome import index


def color_part(h):
    """Optional acceleration. Remove only the singleton link and collision masks."""
    targets = {x for x,n in h.items() if n==61 and h.get(x^1)==61}
    leaves = {x for x,n in h.items() if (n,h.get(x^1)) in ((65,1),(68,4))}
    destinations = defaultdict(list)
    drop = set()
    for a in leaves:
        [t] = [x for x in targets if h.get(a^x)==1 and a^x^1 not in h]
        destinations[t].append(a)
        drop.add(t^a)
    for t in targets:
        if len(destinations[t])!=60:
            raise ValueError("wrong number of leaves")
        drop.update(a^b^1 for a,b in combinations(destinations[t],2))
    if any(h.get(x)!=1 or x^1 in h for x in drop):
        raise ValueError("unknown remainder")
    return {x:n for x,n in h.items() if x not in drop}


def equal_halves(h,u,tags,bits,*,quick=False):
    """Read the actual variable pair and its zero-shift event once per edge."""
    # On a projection to actual local readings, the three (or four)
    # singleton descriptions coincide. Check the exact coverage below.
    twice = {p for p in u if (h[p]==3 if quick else 2<=h[p]<=3)}
    portions = [(x,p) for x in tags for p in twice if x^p in twice]
    seen = {}
    for b in bits:
        candidates = ([[r for r in twice if r^b^side in u] for side in range(2)]
                      if quick else [[r for pair in splits(u,b^side) for r in pair]
                                     for side in range(2)])
        for side,first in enumerate(candidates):
            for r in first:
                for s in candidates[1-side]:
                    y = r^s
                    if y not in tags:
                        continue
                    for x,p in portions:
                        if x!=y and (p==r or p^r in u):
                            key = tuple(sorted((x,y)))
                            if seen.setdefault(key,b^side)!=b^side:
                                raise ValueError("multiple controls")
    if len(set(x for e in seen for x in e))!=2*len(seen):
        raise ValueError("reused shift endpoint")
    return seen


def packets(forms,*,joiner=None,stats=None,quick=True):
    """Return (fixed ones, tuple of signed shift events) at each quinary torus."""
    h = Counter(forms)
    u = unmated(h)
    def tags(a,b):
        return {x for x,n in h.items() if x>=2 and n==a and h.get(x^1)==b}
    ordinary = tags(12,4)
    ones,zeros = tags(24,6),tags(27,9)
    pts = {v for v in u if h[v]>=4}
    g = nx.Graph()
    g.add_nodes_from(ordinary|ones|zeros)
    ss = {x for x in u if h[x]==2} if quick else u
    for x,p,r in join(ordinary|ones|zeros,ss,pts,joiner):
        g.add_edge(x,p)
        g.add_edge(x,r)
    if stats is not None:
        stats["cut"] = sorted(len(c&ordinary) for c in nx.connected_components(g))
    hits = equal_halves(h,u,ordinary,controls(h),quick=quick)
    g.add_edges_from(hits)
    parts = list(nx.connected_components(g))
    loc = {x:i for i,c in enumerate(parts) for x in c}
    events = [[] for _ in parts]
    for (x,y),t in hits.items():
        events[loc[x]].append(t^1)
    result = []
    for c,seq in zip(parts,events,strict=True):
        fixed,r = divmod(len(c&ones),2)
        if r or len(c&ordinary)!=300+len(seq)-fixed-len(c&zeros):
            if quick:
                return packets(h,joiner=joiner,stats=stats,quick=False)
            raise ValueError("incomplete packet")
        result.append((fixed,tuple(sorted(seq))))
    if stats is not None:
        stats.update(packets=len(parts),shifts=len(hits),ones=len(ones)//2,zeros=len(zeros),
                     quick=quick)
        # Before any field row scaling, every event is the literal shift.
        stats["marker_shifts"] = tuple(v for _,a in result for v in a
                                       if h[v]==h[v^1]==4)
    return tuple(sorted(result))


def five(forms, *, joiner=None, stats=None, packet_rows=None):
    h = Counter(forms)
    keep = sorted(t for t in controls(h) if h[t]!=2)
    basis = Space(5,keep)
    for fixed,seq in packets(h,joiner=joiner,stats=stats):
        row = Counter({():fixed})
        for x in seq:
            row[x&-2,] += 1-2*(x&1)
            row[()] += x&1
        if packet_rows is not None:
            packet_rows.append(dict(row))
        basis.add(row)
    return basis.on(keep) if keep else []


def orient(forms,groups,marker,local,stats):
    """The unique group with 3 mod 5 site terms ends at this marker."""
    owner = {forms[j]&-2:(g,(forms[j]&1)^(1-s))
             for g,part in enumerate(groups) for j,s in part}
    flips = {}
    for q,rows in local.items():
        visits = Counter()
        for row in rows:
            m = row.get((marker&-2,),0)*(1-2*(marker&1))%q
            if not m:
                continue
            terms = defaultdict(list)
            for k,a in row.items():
                if k and k[0] in owner and a%q:
                    g,neg = owner[k[0]]
                    terms[g].append((1-2*neg)*a*pow(m,-1,q)%q)
            [g] = [i for i,v in terms.items() if len(v)%5==3]
            [ratio] = set(terms[g])
            flip = int(ratio==q-1)
            if ratio not in (1,q-1) or flips.setdefault(g,flip)!=flip:
                raise ValueError("inconsistent marker orientation")
            visits[len(terms[g])] += 1
        stats[q]["endings"] = dict(visits)
    stats["oriented"] = len(flips)
    return tuple(tuple((j,s^flips.get(i,0)) for j,s in part)
                 for i,part in enumerate(groups))


def endpoints(chart,visible):
    """One linear check of all endpoint counts. None does not certify failure."""
    d = (13*visible,)*len(chart.groups)
    for q in (3,5):
        for a,c in zip(chart.checks[q],chart.constants[q],strict=True):
            if (c+sum(a)*(1+13*visible))%q:
                return None
    return d


def placement(reports):
    """A marker setting and actual numbered site bits without a coset search."""
    from joint_cover_on_reindexed_demand_checks import assignment
    for b,a in enumerate(reports):
        d = endpoints(a,b)
        if d is not None:
            return b,assignment(a.groups,d)
    raise ValueError("no uniform extreme on either trial")


def observed(forms,marker,*,joiner=None,stats=None,direct=False):
    """Read two affine systems for each marked bit. Inputs use bit zero as one."""
    if stats is None:
        stats = {}
    groups = index(forms)
    ids = {forms[j]:j for g in groups for j,_ in g}
    h = color_part(Counter(forms))
    if marker<2 or h.get(marker)!=4 or h.get(marker^1)!=4:
        raise ValueError("bad Dense marker")
    stats["color_keys"] = len(h)
    local = {3:[],5:[]}
    equations = {q:f(h,joiner=joiner,stats=stats.setdefault(q,{}),packet_rows=local[q])
                 for q,f in ((3,three),(5,five))}
    if not direct:
        groups = orient(forms,groups,marker,local,stats)
    return tuple(align({q:list(numbered(equations[q],q,ids,marker,b)) for q in (3,5)},
                       partition=groups) for b in (0,1))


def normalized(rows,rhs,marker,budget):
    """True prescribed layout only. No outer cube or field moment elimination."""
    from operator import index as integer
    marker,budget = integer(marker),integer(budget)
    size = len(rhs)
    if len(rows)!=size or 8*budget!=size or any(x not in (0,1) for x in rhs):
        return None
    rows = [tuple(map(integer,r)) for r in rows]
    if any(len(set(r))!=3 or any(x<0 or x>=size for x in r) for r in rows):
        return None
    spec = dimensions(rows,marker,size)
    if spec is None or spec[0]<64:
        return None
    q = spec[0]
    space = affine(rows,bytes(map(int,rhs)))
    if space is None:
        return None
    forms = inverse(list(diagonal(space,spec)),q,next(moduli(q)),q//64)
    return None if forms is None else (forms,space[marker])


def read(rows,rhs,marker,budget,*,direct=False):
    data = normalized(rows,rhs,marker,budget)
    return None if data is None else observed(*data,direct=direct)
