"""A raw shifted SAT file with a projected readout, hidden large fibers and dense phase rows."""
from fractions import Fraction
from functools import lru_cache

from chosen_overlaps_on_sat_formulas_with_a_counted_fiber import ReceivedFiberFormula, joined_formula
from listing_two_phase_words_with_conditional_walsh_queries import soft
from quantum_source_fingerprint import character
from received_two_phase_sat_shift_formulas import paired_quadratic, permutation, raw_score


def projected_formula(width, a, b, kernel, *, corrupt=False):
    if width<8 or width%4:
        raise ValueError("the two equal parts of the first outcome must both have even length")
    upper=[(i+1 if a>>i&1 else -(i+1),) for i in range(width//2,width)]
    return [*joined_formula(width,a,b,kernel,corrupt=corrupt),*upper]


class ReceivedProjectedFormula:
    def __init__(self, clauses):
        self.clauses=tuple(clauses)
        pins=[c[0] for c in self.clauses if len(c)==1]
        width=8
        def count(m):
            return (1+m+m*(m-1)//2)**2+1+m//2
        while count(width)<len(pins):
            width+=4
        if count(width)!=len(pins):
            raise ValueError("the received observations have no registered width")
        half=width//2
        high_pins=[x for x in pins if abs(x)<=width]
        if sorted(map(abs,high_pins))!=list(range(half+1,width+1)):
            raise ValueError("one pin is required on each high primary wire")
        self.half_mask=(1<<half)-1
        self.upper=sum((x>0)<<(abs(x)-half-1) for x in high_pins)
        self.core=ReceivedFiberFormula(c for c in self.clauses if len(c)!=1 or abs(c[0])>width)
        self.width,self.half=width,half
        self._row=lru_cache(maxsize=None)(self._compute_first_row)

    def _compute_first_row(self,y):
        (s,sign),=self.core.sparse_row(True,y).items()
        if s not in (self.core.tag,self.core.tag|1):
            sign*=1-2*paired_quadratic((s^(s>>self.half))&self.half_mask,self.half)
        return s,sign

    def first_bit(self,x,y):
        s,sign=self._row(y)
        return int(character(s,x)*sign<0)

    def second_bit(self,u,v):
        bit=self.core.second_bit(u,v)
        return bit ^ (paired_quadratic(v,self.width) if u in (self.core.tag,self.core.tag|1) else 0)

    def projection(self,_b):
        return [((1<<i)|(1<<(self.half+i))) for i in range(self.half)],0

    def complete(self,label):
        lowxor,b=label
        if not 0<=lowxor<=self.half_mask:
            raise ValueError("the reported first outcome has the wrong width")
        a=(self.upper<<self.half)|(self.upper^lowxor)
        _,values=self.core.complete((a,b))
        return raw_score(self.clauses,values),values

    def clipped_second(self,u,beta):
        """Polynomial exact list at a requested cutoff, from the received phase definition."""
        if u in (self.core.tag,self.core.tag|1):
            amplitude=Fraction(1,1<<self.half)
            if amplitude<=beta:
                return {}
            # In this branch the number of entries is strictly less than 1/beta^2.
            drift=permutation(u,self.width,inverse=True)
            return {t:soft(amplitude*(1-2*paired_quadratic(t^drift,self.width)),beta)
                    for t in range(1<<self.width)}
        return {permutation(u,self.width,inverse=True):1-beta}
