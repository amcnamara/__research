"""Exact measured draws from packed information sets on either old SAT prism shore."""

from collections import Counter
from fractions import Fraction

from binary_column_base_packing import LinearBasis, dual_units, pack_copies, set_bits
from binary_features_in_the_measured_planar_sat_reference import feature_expressions
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, ReceivedMatchingReference, indicator_columns, rational_index,
)
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference


def affordable_packing(columns, h):
    """Stop once the proposal mass is below e, otherwise maximize the packing."""
    upper = min(h.bit_length(), len(columns)//h) if h else 0
    if upper:
        bases, _ = pack_copies(columns,h,upper)
        if bases:
            return bases
    low, best = 0, ()
    while upper-low>1:
        mid = (low+upper)//2
        trial,_ = pack_copies(columns,h,mid)
        if trial:
            low,best = mid,trial
        else:
            upper = mid
    return best


def preferred(units, bits):
    word = 0
    for unit,bit in zip(units,bits,strict=True):
        if bit:
            word ^= unit
    return word


class InformationShore:
    """The actual three fillings on each edge enter through at most one indicator."""

    def __init__(self, law, old, logical):
        self.old,self.n = old,law.n
        self.fills,tokens,columns,target = indicator_columns(law,old,logical)
        try:
            raw = feature_expressions(columns,target)
        except ValueError as exc:
            if str(exc)=="inconsistent feature parities":
                raise EmptyShore("incompatible affine shore checks") from exc
            raise
        if len(set(e for e,_ in tokens)) < len(tokens):
            raise ValueError("two surviving indicators on a single ternary edge")
        axes = sorted(set(i for value in raw for i in set_bits(value>>1)))
        self.h = h = len(axes)
        rename = {i:1<<j for j,i in enumerate(axes)}
        self.forms = {}
        biases = Counter()
        constant = 3**(len(self.fills)-len(tokens))
        for (edge,state),value in zip(tokens,raw,strict=True):
            mask = sum(rename[i] for i in set_bits(value>>1))
            offset = value&1
            self.forms[edge] = state,mask,offset
            constant <<= 1-offset
            if mask:
                biases[mask] += 1-2*offset
        self.costs = [(m,int(b<0),abs(b)) for m,b in biases.items() if b]
        self.scale = constant << sum(w*sign for _,sign,w in self.costs)
        # Unit tickets are disjoint up to the actual signed multiplicity.
        self.tickets = [(mask,sign) for mask,sign,w in self.costs for _ in range(w)]
        self.bases = affordable_packing({i:v[0] for i,v in enumerate(self.tickets)},h)
        self.k = k = len(self.bases)
        self.units = [dual_units([self.tickets[i][0] for i in b]) for b in self.bases]
        self.normalizer = (1+Fraction(1,1<<k))**h
        self.upper = self.scale*self.normalizer
        candidates = {0}
        for b,units in zip(self.bases,self.units,strict=True):
            candidates.add(preferred(units,(self.tickets[i][1] for i in b)))
        for reverse in (False,True):
            span,chosen = LinearBasis(),[]
            for m,s,w in sorted(self.costs,key=lambda v:v[2],reverse=reverse):
                if span.insert(m,len(chosen)):
                    chosen.append((m,s))
            for j in range(h):
                if span.insert(1<<j,len(chosen)):
                    chosen.append((1<<j,0))
            candidates.add(preferred(dual_units([m for m,_ in chosen]),(s for _,s in chosen)))
        self.witness = min(candidates,key=lambda x:(self.loss(x),x))
        self.lower = self.scale >> self.loss(self.witness)

    def loss(self, x):
        return sum(w for mask,s,w in self.costs if (mask&x).bit_count()%2 != s)

    def envelope(self, x):
        if not self.k:
            return Fraction(1)
        total = Fraction(0)
        for b in self.bases:
            errors = sum((self.tickets[i][0]&x).bit_count()%2 != self.tickets[i][1] for i in b)
            total += Fraction(1,1<<(self.k*errors))
        return total/self.k

    def propose(self, rng):
        if not self.k:
            return rng.getrandbits(self.h)
        j = rng.randrange(self.k)
        bits = (self.tickets[i][1] ^ (rng.randrange((1<<self.k)+1)==0) for i in self.bases[j])
        return preferred(self.units[j],bits)

    def lift(self, x, rng):
        word = self.old
        for edge,fill in enumerate(self.fills):
            if edge in self.forms:
                state,mask,offset = self.forms[edge]
                bit = offset ^ ((x&mask).bit_count()%2)
                fill = [w for i,w in enumerate(fill) if (i==state)==bit]
            word |= rng.choice(fill) << (self.n+12*edge)
        return word

    def attempt(self, rng):
        x = self.propose(rng)
        probability = Fraction(1,1<<self.loss(x))/self.envelope(x)
        assert probability <= 1
        if rng.randrange(probability.denominator) < probability.numerator:
            return self.lift(x,rng)
        return None


class PackedPrismReference:
    """Joint exact rejection. A failed proposal restarts the entire shore/thermal race."""

    shore_type = InformationShore
    _checked_tap = MeasuredShoreReference._checked_tap
    draw_pair = MeasuredShoreReference.draw_pair

    def __init__(self, reader, pins, observations, *, weight=None, trial_limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        ReceivedMatchingReference.__init__(self,reader,pins,self.observations,weight=weight)
        if not 0 < self.law.q < 1:
            raise ValueError("the penalty ratio must be strictly between zero and one")
        self.weights = [s.upper for s in self.shores] + [self.fiber.logical_count*self.law.q]
        self.bound = sum(self.weights)/sum(s.lower for s in self.shores)
        if trial_limit is None:
            trial_limit = self.law.N**2
        if self.bound > trial_limit:
            raise ValueError("packed information sets exceed the certified trial budget")

    def logical_draw(self,rng):
        while True:
            j = rational_index(self.weights,rng)
            if j < len(self.shores):
                word = self.shores[j].attempt(rng)
                if word is not None:
                    return word
            else:
                word = self.fiber.uniform_logical(rng)
                gap = self.law.energy(word)-self.law.floor
                if gap<0:
                    raise ArithmeticError("a word violated the old minimum")
                q = self.law.q
                if gap and rng.randrange(q.denominator**(gap-1)) < q.numerator**(gap-1):
                    return word

    def draw(self,rng):
        return self.fiber.lift(self.logical_draw(rng),rng)


def measured_prism_pair(printed,pins,observations,query,rng):
    reader = NumberedCyclicSAT(printed)
    return PackedPrismReference(reader,pins,observations).draw_pair(query,rng)
