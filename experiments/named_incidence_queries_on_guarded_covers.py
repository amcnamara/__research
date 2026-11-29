"""Adaptive named reads of the signed incidence permutations and their printed guard packets."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, perm, prod

from local_terms_on_guarded_matching_covers import (
    cover_offsets, incidence_cover, opposed_literal_word, source_clauses)
from physical_gibbs_comparisons_on_signed_matching_sources import (
    exact_one_rows, guarded_three_contact_source, read_source)


def hidden_cover(repeats, sheets, planted, rng):
    """Independently rename every clause and variable fiber before granting address access."""
    cover = incidence_cover(repeats,sheets,planted,rng)
    def shuffle():
        labels = list(range(sheets))
        rng.shuffle(labels)
        return labels
    var_labels = [shuffle() for _ in range(3)]
    for row in cover:
        clause_labels = shuffle()
        for i,values in enumerate(row):
            mapping = [None]*sheets
            for old,v in enumerate(values):
                mapping[clause_labels[old]] = var_labels[i][v]
            row[i] = mapping
    return cover


class Incidences:
    def __init__(self, cover):
        self.sheets = len(cover[0][0])
        self.types = len(cover)
        self._table = {}
        for j,row in enumerate(cover):
            for i,p in enumerate(row):
                inv = [None] * self.sheets
                for t,v in enumerate(p):
                    inv[v] = t
                self._table[j,i,False] = p
                self._table[j,i,True] = inv
        self.reads = 0

    def read(self, j, i, value, inverse=False):
        self.reads += 1
        return self._table[j,i,inverse][value]


def signed_step(oracle, source, left_type, right_type):
    """Follow source A to B through one old row, then back to A through a second."""
    left = oracle.read(left_type,0,source,True)
    middle = oracle.read(left_type,1,left)
    right = oracle.read(right_type,1,middle,True)
    target = oracle.read(right_type,0,right)
    return target,(left_type*oracle.sheets+left,right_type*oracle.sheets+right)


def opposite_cycle(oracle, count, start=0):
    """Report actual old row indices contradicting first/second opposition, or an empty tuple."""
    if not 1 <= count <= oracle.sheets or oracle.types < 8:
        raise ValueError("invalid tested orbit length or literal alphabet")
    orbit = [start]
    index = {start:0}
    paths = []
    while len(orbit) < count:
        nxt,route = signed_step(oracle,orbit[-1],0,3)
        if nxt in index:
            return ()
        index[nxt] = len(orbit)
        orbit.append(nxt)
        paths.append(route)
    for i,u in enumerate(orbit):
        v,opposite = signed_step(oracle,u,1,4)
        if v in index:
            lo,hi = sorted((i,index[v]))
            return tuple(row for edge in paths[lo:hi] for row in edge) + opposite
    return ()


def verify_opposition(rows, certificate):
    odd = set()
    value = 0
    for j in certificate:
        a,b,_ = rows[j]
        odd.symmetric_difference_update((abs(a),abs(b)))
        value ^= 1 ^ int(a < 0) ^ int(b < 0)
    return not odd and value == 1


def unplanted_detection(sheets, count):
    if not 1 <= count <= sheets:
        raise ValueError("invalid orbit length")
    miss = Fraction(comb(sheets-count,count),comb(sheets,count))
    return Fraction(sheets-count+1,sheets) * (1-miss)


def read_old_word(oracle):
    """Read the two needed literal endpoints in every original clause."""
    s = oracle.sheets
    rows = []
    for j in range(oracle.types):
        for t in range(s):
            a,b = (oracle.read(j,i,t) + i*s + 1 for i in range(2))
            rows.append((a*(1-2*(j&1)),b*(1-2*((j>>1)&1)),2*s+1))
    return opposed_literal_word(rows,3*s)


def exact_minimum(cover):
    """Enumerate the first two old fibers and choose the optimal third fiber."""
    s = len(cover[0][0])
    patterns = Counter((row[0][t],row[1][t],row[2][t],j%8)
                       for j,row in enumerate(cover) for t in range(s))
    best,word = s*len(cover)+1,None
    for x,y in product(range(1<<s),repeat=2):
        costs = [[0,0] for _ in range(s)]
        for (a,b,c,corner),times in patterns.items():
            if x>>a&1 == corner&1 and y>>b&1 == (corner>>1)&1:
                costs[c][corner>>2] += times
        loss = sum(min(pair) for pair in costs)
        if loss < best:
            z = sum((p[1] < p[0]) << i for i,p in enumerate(costs))
            word = x | y << s | z << (2*s)
            best = loss
    return best,word


def transcript_probability(sheets, edges, planted):
    """Exact probability of named entries, in either direction, before conditioning on the promise.

    Each edge is (clause type, literal position, clause sheet, variable sheet).
    """
    edges = tuple(sorted(set(edges)))
    table = defaultdict(list)
    graph = defaultdict(list)
    for j,i,t,v in edges:
        if j < 0 or i not in range(3) or not (0 <= t < sheets and 0 <= v < sheets):
            raise ValueError("invalid entry")
        table[j,i].append((t,v))
        a,b = (j+3,t),(i,v)
        delta = cover_offsets(j,True)[i]
        graph[a].append((b,delta))
        graph[b].append((a,delta))
    for cells in table.values():
        if len({t for t,_ in cells}) != len(cells) or len({v for _,v in cells}) != len(cells):
            return Fraction(0)
    if not planted:
        return Fraction(1,prod(perm(sheets,len(cells)) for cells in table.values()))
    if sheets%2:
        raise ValueError("hidden colors need even fibers")
    labels = {}
    components = []
    for start in graph:
        if start in labels:
            continue
        part = [start]
        labels[start] = 0
        for a in part:
            for b,delta in graph[a]:
                value = labels[a] ^ delta
                if b in labels:
                    if value != labels[b]:
                        return Fraction(0)
                else:
                    labels[b] = value
                    part.append(b)
        components.append(part)
    total = Fraction(0)
    half = sheets//2
    for flips in product(range(2),repeat=len(components)):
        bits = {v:labels[v]^flip for part,flip in zip(components,flips,strict=True) for v in part}
        counts = defaultdict(lambda:[0,0])
        for (kind,_),b in bits.items():
            counts[kind][b] += 1
        mass = Fraction(1)
        for n0,n1 in counts.values():
            mass *= Fraction(perm(half,n0)*perm(half,n1),perm(sheets,n0+n1))
        if not mass:
            continue
        for (j,_),cells in table.items():
            ones = sum(bits[j+3,t] for t,_ in cells)
            mass /= perm(half,ones)*perm(half,len(cells)-ones)
        total += mass
    return total


class IndexedGuard:
    """Simulate an emitted signed clause or a lexicographically sorted packet with named incidences."""

    def __init__(self, oracle):
        self.oracle = oracle
        self.sheets = s = oracle.sheets
        self.types = b = oracle.types
        self.n = 3*s
        self.m = b*s
        self.logical = self.n+5*self.m
        self.first_helper = 3*self.logical+1
        self.heavy = self.n*(b+1)
        ids = list(range(s))
        proxy = [[ids]*3 for _ in range(b)]
        self.template = guarded_three_contact_source(source_clauses(proxy),self.n)
        self.sorted_template = read_source(self.template.clauses,self.template.width).packets
        self.ordinal = {}
        for j,packet in enumerate(self.sorted_template):
            h = packet[-1][0]+1-self.first_helper
            if 0 <= h < self.heavy:
                self.ordinal[divmod(h,b+1)] = j

    def _occurrence(self, v, slot):
        if slot == 0:
            return 3*v+1
        kind,u = divmod(v,self.sheets)
        j = slot-1
        t = self.oracle.read(j,kind,u,True)
        return 3*self.n + 15*(j*self.sheets+t) + 8+3*kind

    def _wire(self, v, slot):
        a = self._occurrence(v,slot)
        b = self._occurrence(v,(slot+1) % (self.types+1))
        h = self.first_helper + v*(self.types+1)+slot
        return a,-b,h

    def numbered_row(self, index):
        packet,corner = divmod(index,5)
        h = packet-self.logical
        if 0 <= h < self.heavy:
            return exact_one_rows(self._wire(*divmod(h,self.types+1)))[corner]
        return self.template.clauses[index]

    def sorted_packet(self, index):
        template = self.sorted_template[index]
        h = template[-1][0]+1-self.first_helper
        if not 0 <= h < self.heavy:
            return template
        v,slot = divmod(h,self.types+1)
        if 0 < slot < self.types:
            kind,t = divmod(v,self.sheets)
            v = kind*self.sheets+self.oracle.read(slot-1,kind,t)
        return tuple((abs(x)-1,int(x<0)) for x in sorted(self._wire(v,slot),key=abs))


class PacketIncidences:
    """Read the four test types from a public ordinal directory and supplied sorted packets."""

    def __init__(self, sheets, types, ordinal, packet_reader):
        self.sheets = sheets
        self.types = types
        self.ordinal = ordinal
        self._get = packet_reader
        self.reads = 0

    def packet(self, v, slot):
        self.reads += 1
        return self._get(self.ordinal[v,slot])

    def read(self, j, i, value, inverse=False):
        if not 0 <= j < self.types-1:
            raise ValueError("use nonterminal row types for the cycle detector")
        if not inverse:
            packet = self.packet(i*self.sheets+value,j+1)
            helper = packet[-1][0] - 3*(3*self.sheets+5*self.types*self.sheets)
            return (helper//(self.types+1)) % self.sheets
        label = value
        for slot in range(j+1):
            packet = self.packet(i*self.sheets+label,slot)
            endpoint, = (site for site,sign in packet if sign)
            row = (endpoint-9*self.sheets)//15
            label = row % self.sheets
        return label
