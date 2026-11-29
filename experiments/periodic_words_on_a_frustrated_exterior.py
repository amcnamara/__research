"""Read a hidden 60-cycle word from signed ordinary clauses and score both native lifts."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import factorial

import numpy as np
from sympy import Matrix, ones

from gaussian_witnesses_on_signed_ordinary_triples import loss
from rational_grams_for_periodic_exterior_words import correlation_gram
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


PERIOD = 60
WEAK_DEGREE = 30_720_000


@cache
def polygon():
    """Rational polygon vertices with Euclidean error below 10^-5."""
    points = []
    for index in range(PERIOD):
        quarter, offset = divmod(index,15)
        angle = Fraction(355*offset,113*30)
        x = sum((-1)**k*angle**(2*k)/factorial(2*k) for k in range(10))
        y = sum((-1)**k*angle**(2*k+1)/factorial(2*k+1) for k in range(10))
        for _ in range(quarter):
            x,y = -y,x
        points.append((Fraction(round(x*10**8),10**8),Fraction(round(y*10**8),10**8)))
    return tuple(points)


def label_by_anchors(gram, first, second):
    points = polygon()
    norms = [x*x+y*y for x,y in points]
    labels = []
    for site in range(gram.cols):
        x,y = Fraction(gram[first,site]),Fraction(gram[second,site])
        labels.append(max(range(PERIOD),key=lambda k:2*(x*points[k][0]+y*points[k][1])-norms[k]))
    return labels


@cache
def phase_patterns():
    bits = tuple(i%2 if i<30 else 0 for i in range(PERIOD))
    return tuple(sorted({tuple(bits[(sign*i+shift)%PERIOD]^flip for i in range(PERIOD))
                         for sign in (-1,1) for shift in range(PERIOD) for flip in (0,1)}))


@dataclass
class PeriodicResult:
    word: dict
    failures: int
    candidates: int
    method: str


class ExteriorInput:
    def __init__(self, rows, count=None):
        self.rows = tuple(tuple(r) for r in rows)
        if not self.rows or any(len(r)!=3 or len(set(map(abs,r)))!=3 or
                                any(type(v) is not int or not v for v in r) for r in self.rows):
            raise ValueError("expected nonempty proper signed ternary rows")
        degree = Counter(abs(v) for r in self.rows for v in r)
        if count is None:
            sizes, remainder = divmod(2*len(self.rows),WEAK_DEGREE)
            apparent = sum(d>30 for d in degree.values())
            count = (sizes if not remainder and sizes >= PERIOD and sizes%PERIOD == 0
                     else PERIOD*max(1,(apparent+PERIOD//2)//PERIOD))
        if not 1 <= count <= len(degree):
            raise ValueError("could not identify the size of the exterior")
        self.sites = tuple(sorted(sorted(degree,key=lambda v:(-degree[v],v))[:count]))
        high = {v:i for i,v in enumerate(self.sites)}
        self.low = tuple(sorted(set(degree)-set(high)))
        low = {v:i for i,v in enumerate(self.low)}
        self.unsigned = np.zeros((count,count),dtype=np.int64)
        self.signed = self.unsigned.copy()
        self.extra = []
        self.stars = defaultdict(list)
        indexed = []
        for row in self.rows:
            outside = [v for v in row if abs(v) in high]
            if len(outside)!=2:
                self.extra.append(row)
                continue
            a,b = outside
            p = next(v for v in row if abs(v) not in high)
            i,j = high[abs(a)],high[abs(b)]
            self.unsigned[i,j] += 1
            self.unsigned[j,i] += 1
            weight = 1 if (a<0)!=(b<0) else -1
            self.signed[i,j] += weight
            self.signed[j,i] += weight
            self.stars[abs(p)].append((i,j,1^(a<0)^(b<0)^(p<0)))
            indexed.append((i,j,int(a<0),int(b<0),2*low[abs(p)]+int(p<0)))
        self.indexed = np.asarray(indexed,dtype=np.int64).reshape((-1,5)).T

    def score(self, bits):
        i,j,a,b,p = self.indexed
        critical = (bits[i]==a)&(bits[j]==b)
        counts = np.bincount(p[critical],minlength=2*len(self.low)).reshape((-1,2))
        low = (counts[:,0]>counts[:,1]).astype(np.int8)
        spent = int(np.minimum(counts[:,0],counts[:,1]).sum())
        if self.extra:
            spent += loss(self.extra,self.word(bits,low))
        return spent,low

    def word(self, bits, low):
        return dict(zip(self.sites,map(int,bits))) | dict(zip(self.low,map(int,low)))

    def parity_patterns(self, labels, gauge):
        """Two complete matching rows give edge differences up to one flip per matching."""
        votes = [Counter(),Counter()]
        for rows in self.stars.values():
            if len(rows)!=30:
                continue
            edges = {}
            for a,b,rhs in rows:
                i,j = labels[a],labels[b]
                if (i-j)%PERIOD==1:
                    i,j = j,i
                if (j-i)%PERIOD!=1 or i in edges:
                    break
                edges[i] = int(rhs)^int(gauge[a])^int(gauge[b])
            else:
                parity = min(edges)%2
                order = range(parity,PERIOD,2)
                if all(i in edges for i in order):
                    votes[parity][tuple(edges[i]^edges[parity] for i in order)] += 1
        if not all(votes):
            return
        records = [max(v,key=v.get) for v in votes]
        for even in (0,1):
            for odd in (0,1):
                values = [0]
                for i in range(PERIOD):
                    values.append(values[-1]^records[i%2][i//2]^(odd if i%2 else even))
                if values[-1]==values[0]:
                    yield tuple(values[:-1])
                    yield tuple(1-x for x in values[:-1])


def read_periodic_word(rows, count=None, grams=None, seek_perfect=False):
    """Return a verified strict word, or the cheapest tested word on an uncovered input."""
    data = ExteriorInput(rows,count)
    n,s = len(data.sites),len(data.rows)
    best = None
    tried = set()

    def try_labels(labels, gauge, method):
        nonlocal best
        labels = np.asarray(labels,dtype=np.int64)
        gauge = np.asarray(gauge,dtype=np.int8)
        patterns = (*data.parity_patterns(labels,gauge),*phase_patterns())
        for pattern in patterns:
            bits = gauge^np.asarray(pattern,dtype=np.int8)[labels]
            key = bits.tobytes()
            if key in tried:
                continue
            tried.add(key)
            spent,low = data.score(bits)
            if best is None or spent<best.failures:
                word = data.word(bits,low)
                if loss(data.rows,word)!=spent:
                    raise ArithmeticError("the optimized pivot count disagrees with the received rows")
                best = PeriodicResult(word,spent,len(tried),method)
                if not spent:
                    return

    if grams is None:
        # This trial gives an immediate literal certificate when the lift is intact.
        try:
            _, signed_frame = np.linalg.eigh(data.signed)
            _, circle_frame = np.linalg.eigh(data.unsigned-2*s/(n*n))
            phase = np.arctan2(circle_frame[:,-2],circle_frame[:,-1])
            labels = np.rint((phase-phase[0])*PERIOD/(2*np.pi)).astype(int)%PERIOD
            try_labels(labels,signed_frame[:,-1]<0,"spectral trial")
        except (IndexError,ValueError,np.linalg.LinAlgError):
            pass
        if best is not None and (best.failures==0 or (not seek_perfect and 32*best.failures<3*s)):
            return best
        signed = Matrix(data.signed.tolist())
        circle = Matrix(data.unsigned.tolist())-Fraction(2*s,n*n)*ones(n)
        tol = Fraction(s,10**10*(n if seek_perfect else 1))
        grams = correlation_gram(signed,tol), correlation_gram(circle,tol)
    signing, circle = grams
    if signing.shape!=(n,n) or circle.shape!=(n,n):
        raise ValueError("Gram dimensions do not match the selected exterior")
    gauges = {tuple(int(bool(signing[root,i]<0)) for i in range(n)) for root in range(n)}
    for u in range(n):
        for v in sorted(range(n),key=lambda j:abs(circle[u,j])):
            if u==v:
                continue
            labels = label_by_anchors(circle,u,v)
            for gauge in gauges:
                try_labels(labels,gauge,"Gram anchor rows")
                if best is not None and (best.failures==0 or (not seek_perfect and 32*best.failures<3*s)):
                    return best
    if best is None:
        try_labels([0]*n,[0]*n,"constant exterior")
    return best


def read_periodic_print(printed, count=None, seek_perfect=False):
    printed = tuple(tuple(r) for r in printed)
    rows,decorated,mapping = recover_printed_junctions(printed)
    result = read_periodic_word(rows,count,seek_perfect=seek_perfect)
    word = _physical_word(printed,rows,decorated,mapping,result.word,result.failures)
    return word,result
