"""Locate disjoint variable-check/clause-check pairs in the physically emitted binary guard."""

from dataclasses import dataclass
from fractions import Fraction

from binary_guard_marginal_on_reordered_matching_covers import integrated_guard_wire
from reprinting_ordinary_loss_at_binary_rank import proper_rows


@dataclass(frozen=True)
class FocalGuards:
    clause: int
    literal: int
    pair: tuple
    zero_guards: frozenset
    footprint: frozenset
    ground: tuple


class EmittedIncidences:
    def __init__(self,rows,n=None):
        self.rows,self.n = proper_rows(rows,n)
        self.length = self.n+len(self.rows)
        self.occurrences = [set() for _ in range(self.n)]
        for j,row in enumerate(self.rows):
            for v in row:
                self.occurrences[abs(v)-1].add(j)
        if not self.rows or not all(self.occurrences):
            raise ValueError("the printed guard needs a nonempty proper formula with all names used")
        self.degree = max(map(len,self.occurrences))

    def focal(self,j,i):
        if not 0<=j<len(self.rows) or i not in (0,1,2):
            raise ValueError("invalid named literal")
        row = self.rows[j]
        v = abs(row[i])-1
        clause_guard = self.n+j
        other = [lit for index,lit in enumerate(row) if index!=i]
        neighbors = set.union(*(self.occurrences[abs(lit)-1] for lit in row))-{j}
        zeros = {abs(lit)-1 for lit in other}|{self.n+h for h in neighbors}
        pair = (v,clause_guard)
        footprint = zeros|set(pair)|{(u+step)%self.length for u in pair for step in (-1,1)}
        k = sum(lit<0 for lit in other)
        s = int(row[i]<0)
        return FocalGuards(j,row[i],pair,frozenset(zeros),frozenset(footprint),((1,k+s),(2,2*k+1)))

    def pack(self,left):
        left = set(left)
        if not left<=set(range(self.length)):
            raise ValueError("cut uses an unknown guard site")
        used = set()
        result = []
        # Omitting the two end clauses avoids the variable/clause seams for every incidence.
        for j in range(1,len(self.rows)-1):
            row = self.rows[j]
            i = next((i for i,v in enumerate(row) if (abs(v)-1 in left)!= (self.n+j in left)),None)
            if i is None:
                continue
            item = self.focal(j,i)
            if used.isdisjoint(item.footprint):
                result.append(item)
                used.update(item.footprint)
        return tuple(result)

    def exterior(self,item,word,*,balanced=False):
        """Retain a supplied exterior, enforcing inactivity around the three selected old lanes."""
        if type(word) is not int or not 0<=word<1<<self.length:
            raise ValueError("expected one emitted guard word")
        pins = {i:0 for i in item.zero_guards}
        if balanced:
            a,c = item.pair
            for v,value in (((a-1)%self.length,0),((a+1)%self.length,1),
                            ((c-1)%self.length,0),((c+1)%self.length,0)):
                if v in item.pair or (v in pins and pins[v]!=value):
                    raise ValueError("balanced-neighbor pattern conflicts with a mandatory zero")
                pins[v] = value
        for v,value in pins.items():
            word = (word&~(1<<v))|(value<<v)
        return word&~sum(1<<v for v in item.pair)


def focal_ring_table(length,item,outside,beta=256):
    """Every incident ring wire including a direct seam wire, and the focal clause unary."""
    return pair_ring_table(length,item.pair,outside,beta)


def pair_ring_table(length,pair,outside,beta=256):
    """Public ring factors for two emitted addresses without supplying their signed incidence."""
    w = integrated_guard_wire(beta)
    a_site,c_site = pair
    starts = set(pair)|{(v-1)%length for v in pair}
    base = outside&~((1<<a_site)|(1<<c_site))
    rows = []
    for a in (0,1):
        row = []
        for c in (0,1):
            word = base|(a<<a_site)|(c<<c_site)
            weight = 1<<(beta*c)
            for v in starts:
                weight *= w[(word>>v)&1][(word>>((v+1)%length))&1]
            row.append(weight)
        rows.append(tuple(row))
    return tuple(rows)


def read_signs(unsigned,n,guard_counts,beta=256):
    """Infer each named occurrence sign using only the ordered scopes and observed guard histogram."""
    graph = EmittedIncidences(unsigned,n)
    if any(lit<0 for row in graph.rows for lit in row):
        raise ValueError("this decoder receives unsigned positive variable names")
    for word,count in guard_counts.items():
        if type(word) is not int or not 0<=word<1<<graph.length or type(count) is not int or count<0:
            raise ValueError("expected a nonnegative histogram on the complete guard")
    answer = []
    for j,row in enumerate(graph.rows):
        signs = []
        for i in range(len(row)):
            item = graph.focal(j,i)
            a,c = item.pair
            fixed = item.zero_guards|({(v+k)%graph.length for v in item.pair for k in (-1,1)}-set(item.pair))
            mask = sum(1<<v for v in fixed)
            counts = [[0,0],[0,0]]
            for word,count in guard_counts.items():
                if not word&mask:
                    counts[(word>>a)&1][(word>>c)&1] += count
            w = focal_ring_table(graph.length,item,0,beta)
            score = counts[0][0]*counts[1][1]*w[0][1]*w[1][0]-counts[0][1]*counts[1][0]*w[0][0]*w[1][1]
            signs.append((score>0)-(score<0))
        answer.append(tuple(signs))
    return tuple(answer)


def lane_mass(degree,beta=256):
    """Full unscaled trace of one old occurrence ring, including all its directed ternaries."""
    if type(degree) is not int or degree<1:
        raise ValueError("expected a used old name")
    weight = max(1,degree//2)
    w = integrated_guard_wire(beta,weight)
    length = degree+1
    def multiply(a,b):
        return tuple(tuple(sum(a[i][k]*b[k][j] for k in (0,1)) for j in (0,1)) for i in (0,1))
    power = w
    value = ((1,0),(0,1))
    exponent = length
    while exponent:
        if exponent&1:
            value = multiply(value,power)
        exponent >>= 1
        if exponent:
            power = multiply(power,power)
    return Fraction(value[0][0]+value[1][1],1<<(2*beta*weight*length))
