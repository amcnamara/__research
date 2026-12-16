"""Recover a public parity without enumerating the free address suffix.

The address kernel is computed BEFORE propagating the signed circuit.
The second quotient is taken on changes AFTER legal representatives are
fixed. Neither input nor output basis is supplied to this reader.
"""
from collections import defaultdict
from dataclasses import dataclass
from math import comb

from filtering_the_public_prefix_before_choosing_its_difference import (
    impose, solve, parity,
)
from obtaining_a_cut_by_prolonging_the_completed_address_constraints import (
    eliminate, separate, perfect, Cut, weighted,
)
from prolonging_quadratic_tests_on_the_public_address import (
    apply, insert, ones, prolong,
)
from removing_hidden_products_and_periods_of_the_public_diagonal import (
    degree_cap, low_weights,
)
from square_root_gain_from_the_dummy_public_differences import draw
from short_changes_on_all_signed_rows_of_the_public_walk import incidence
from using_one_visible_change_to_correct_the_diagonal import guards


def value(relation,x):
    y = 1+(x<<1)
    return sum((y>>i)&(y>>j)&1 for i,j in relation)%2


def kernel(n,rows):
    return [solve(rows,1<<i) for i in range(n) if i not in rows]


def free_directions(d,relations):
    """Common translation periods of the actual list of equations."""
    rows = {}
    for R in relations:
        derivative = defaultdict(int)
        for i,j in R:
            if i and j and i!=j:
                derivative[i] ^= 1<<(j-1)
                derivative[j] ^= 1<<(i-1)
        for y in derivative.values():
            impose(rows,y,0)
    B = kernel(d,rows)
    remain = {}
    for R in relations:
        c = value(R,0)
        impose(remain,sum((c^value(R,x))<<j for j,x in enumerate(B)),0)
    return [apply(B,x) for x in kernel(len(B),remain)]


def legal(d,relations,cap):
    basis = {}
    for u in free_directions(d,relations):
        insert(basis,u)
    keep = [i for i in range(d) if i not in basis]
    indices = {t:i for i,t in enumerate([0]+[u+1 for u in keep])}
    restricted = [tuple((indices[i],indices[j]) for i,j in R
                        if i in indices and j in indices) for R in relations]
    if keep:
        trace,words = prolong(len(keep),restricted,cap)
        if words is not None:
            words = [sum(1<<keep[i] for i in ones(x)) for x in words]
    else:
        trace = [1]
        words = [0] if not any(value(R,0) for R in relations) else []
    return tuple(basis.values()),trace,words


class Changes:
    """Propagate a packet of addresses in parallel. Only common change
    literals must be forced. There is no choice of an array endpoint.
    """
    def __init__(self,n,H,sites,active,loops):
        self.n = n
        self.sites = sites
        self.active = {t:i for i,t in enumerate(active)}
        self.wires = guards(loops,H)
        occur = defaultdict(list)
        for a,b,c in H:
            if not (abs(a) in sites and abs(b) in sites and abs(c) in sites):
                occur[-a].append((b,c))
                occur[-b].append((a,c))
                occur[-c].append((a,b))
        self.occ = occur

    def packet(self,points):
        top = (1<<len(points))-1
        truth = [0]*(2*self.n+1)
        queue = []
        for t in self.sites:
            v = 0
            if t in self.active:
                i = self.active[t]
                v = sum(((x>>i)&1)<<j for j,x in enumerate(points))
            truth[t] = v
            truth[-t] = v^top
            if v:
                queue.append((t,v))
            if v!=top:
                queue.append((-t,v^top))
        while queue:
            u,M = queue.pop()
            for b,c in self.occ.get(u,()):
                P = M & truth[-b] & ~truth[c]
                if P:
                    if truth[-c]&P:
                        raise ValueError
                    truth[c] |= P
                    queue.append((c,P))
                P = M & truth[-c] & ~truth[b]
                if P:
                    if truth[-b]&P:
                        raise ValueError
                    truth[b] |= P
                    queue.append((b,P))
        out = [0]*len(points)
        for j,u in enumerate(self.wires):
            if truth[u]^truth[-u]!=top:
                raise ValueError
            for i in ones(truth[u]):
                out[i] ^= 1<<j
        return out


def project(basis,x):
    for i in sorted(basis,reverse=True):
        if x>>i&1:
            x ^= basis[i]
    return x


@dataclass
class Decisions:
    loops: tuple
    trace: list
    dimension: int
    representatives: list
    directions: dict
    images: set
    unsafe: int
    calls: int

    def cut(self,n,bits):
        if self.unsafe or not self.images:
            return Cut(bits(n),(),0)
        d = len(self.loops)
        fixed = perfect(tuple(range(1,d+1)),self.images)
        mask = fixed.linear if fixed else draw(d,weighted(self.images),bits)
        return Cut(sum(1<<(t-1) for i,t in enumerate(self.loops)
                       if parity(mask&project(self.directions,1<<i))),(),0)


def collect(loops,trace,subspace,points,visit,cap):
    if points is None:
        return
    d,s = len(loops),len(subspace)
    R = min(s,degree_cap(d,2*d**3))
    if sum(comb(s,j) for j in range(R+1))>cap:
        return
    shifts = list(low_weights(list(subspace),R))
    assert shifts[0]==0
    data = visit([a^x for a in points for x in shifts])
    basis = {}
    starts = []
    for i in range(0,len(data),len(shifts)):
        head = data[i]
        varies = False
        for y in data[i+1:i+len(shifts)]:
            insert(basis,head^y)
            varies |= y!=head
        if head or varies:
            starts.append(head)
    out = {project(basis,z) for z in starts}
    unsafe = sum(project(basis,z)==0 for z in starts)
    return Decisions(loops,trace,s,points,basis,out-{0},unsafe,len(data))


def read(n,H,*,power=3):
    # power is a fixed positive integer of the reader, never part of H.
    assert type(power) is int and power>=1
    d,sites,active = separate(n,H)
    if len(active)!=d or d<4 or d&(d-1) or d>2*n.bit_length()**2:
        return
    active = sorted(active)
    # Restrict to the exterior implications. Keeping all late products
    # is optional here since only exterior minors are needed.
    rels,_ = eliminate(n,[row for row in H if all(abs(t) in sites for t in row)],active)
    loops = tuple(incidence(n,H))
    if len(loops)!=d:
        return
    B,trace,Y = legal(d,rels,n**power)
    if Y is None:
        return
    flow = Changes(n,H,sites,active,loops)
    return collect(loops,trace,B,Y,flow.packet,n**power)


def choose(n,H,bits,*,power=3):
    try:
        result = read(n,H,power=power)
        if result is not None:
            return result.cut(n,bits)
    except (AssertionError,IndexError,ValueError,KeyError,TypeError,ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)
