"""Signed literal initialization and strict parity repair on proper regular OR sources."""

from itertools import product
from random import SystemRandom

from affine_product_side_search import solve_rows
from odd_bases_on_signed_source_clauses import odd_equation


class MajorityParityRepair:
    """Word bits index sorted received site names; the four kernel shifts are recovered from the rows."""

    def __init__(self,rows):
        received = tuple(tuple(row) for row in rows)
        if not received or any(len(row)!=3 or 0 in row or len({abs(v) for v in row})!=3
                               for row in received):
            raise ValueError("expected nonempty proper signed triples")
        self.names = tuple(sorted({abs(v) for row in received for v in row}))
        slots = {v:i+1 for i,v in enumerate(self.names)}
        rows = [tuple(slots[abs(v)]*(1 if v>0 else -1) for v in row) for row in received]
        self.size = len(rows)
        self.incidences = [0]*len(slots)
        self.satisfied = [[0,0] for _ in slots]
        self.right = 0
        equations = []
        for j,row in enumerate(rows):
            scope,rhs = odd_equation(row)
            equations.append((scope,0))
            self.right |= rhs<<j
            for lit in row:
                i = abs(lit)-1
                self.incidences[i] |= 1<<j
                self.satisfied[i][int(lit>0)] |= 1<<j
        degrees = {r.bit_count() for r in self.incidences}
        if len(degrees)!=1:
            raise ValueError("the majority rule here has a common site degree")
        self.degree = degrees.pop()
        _,directions = solve_rows(equations,len(slots))
        basis = [v for v in directions if v]
        if len(basis)!=2:
            raise ValueError("expected a two-dimensional homogeneous parity kernel")
        self.shifts = (0,*basis,basis[0]^basis[1])

    def literal_vote(self,rng):
        word = 0
        for i,(zeros,ones) in enumerate(self.satisfied):
            a,b = zeros.bit_count(),ones.bit_count()
            bit = rng.randrange(2) if a==b else int(b>a)
            word |= bit<<i
        return word

    def syndrome(self,word):
        failed = self.right
        for i,incidence in enumerate(self.incidences):
            if word>>i&1:
                failed ^= incidence
        return failed

    def ordinary_loss(self,word):
        satisfied = 0
        for i,tables in enumerate(self.satisfied):
            satisfied |= tables[word>>i&1]
        return self.size-satisfied.bit_count()

    def visits(self,rng=None,start=None):
        rng = SystemRandom() if rng is None else rng
        word = self.literal_vote(rng) if start is None else start
        if not 0<=word<1<<len(self.names):
            raise ValueError("the starting word is outside the named source cube")
        failed = self.syndrome(word)
        while True:
            losses = tuple(self.ordinary_loss(word^g) for g in self.shifts)
            yield word,failed.bit_count(),losses
            choices = [i for i,hits in enumerate(self.incidences)
                       if 2*(hits&failed).bit_count()>self.degree]
            if not choices:
                return
            i = rng.choice(choices)
            word ^= 1<<i
            failed ^= self.incidences[i]

    def passing_word(self,rng=None,start=None):
        for word,_,losses in self.visits(rng,start):
            for shift,count in zip(self.shifts,losses):
                if 32*count<3*self.size:
                    return word^shift
        return None


def typed_configuration(side,packets,rng):
    """Each packet has 33 even and 31 odd layers of degree 24 on three full shores."""
    if side<2 or side%2 or packets<1:
        raise ValueError("expected a positive packet count and a positive even shore size")
    half = side//2
    for packet in range(packets):
        for parity,layers in ((0,33),(1,31)):
            for _ in range(layers):
                for pattern in range(8):
                    if pattern.bit_count()%2!=parity:
                        continue
                    columns = []
                    for j in range(3):
                        first = 1+j*side+((pattern>>j)&1)*half
                        stubs = list(range(first,first+half))*12
                        rng.shuffle(stubs)
                        columns.append(stubs)
                    for row in zip(*columns):
                        yield row,pattern,packet%128==127


def linear_type_fixture(half,even_degree,odd_degree):
    """Finite distinct-scope table using disjoint slope sets for the two parities."""
    if half<even_degree+odd_degree or not half%2 or min(even_degree,odd_degree)<1:
        raise ValueError("use an odd type class large enough for both slope sets")
    for pattern in range(8):
        starts = [1+2*half*j+half*((pattern>>j)&1) for j in range(3)]
        slopes = (range(even_degree,even_degree+odd_degree) if pattern.bit_count()%2
                  else range(even_degree))
        for slope,i in product(slopes,range(half)):
            yield tuple(starts[j]+(i+j*slope)%half for j in range(3)),pattern,False


def switched_corners(typed,errors,switch,rng,*,plant_votes=False):
    """Print a perfect planting with either strict wrong or strict planted signed votes."""
    errors = set(errors)
    seen = set()
    index = 0
    signed = []
    for i,(row,pattern,reserved) in enumerate(typed):
        if i in errors:
            if seen.intersection(row):
                raise ValueError("marked rows must be a matching")
            seen.update(row)
            corner = rng.choice((3,5,6))
        elif reserved:
            corner = rng.choice((1,2,4,7))
        elif plant_votes:
            corner = 7
        elif pattern.bit_count()%2==0:
            corner = pattern^7
        else:
            corner = pattern^(0,3,5,6)[index%4]
            index += 1
        signed.append(tuple(-v if ((corner>>j)^(switch>>(v-1)))&1 else v
                            for j,v in enumerate(row)))
    if errors.difference(range(len(signed))):
        raise ValueError("a marked row lies outside the source")
    return tuple(signed)
