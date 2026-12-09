"""Forward projected listing with named large fibers carrying nondegenerate quadratic phases."""
from fractions import Fraction
from itertools import combinations
from math import ceil, isqrt

from estimating_fourier_agreement_from_paired_signed_star_queries import combine, heavy_cosets
from listing_two_phase_words_with_conditional_walsh_queries import list_scalar
from quantum_source_fingerprint import character
from semilinear_shift_grouping import linear, solver
from ternary_stars_binary_gauss import binary_phase, gauss


class QuadraticRow:
    """A recovered circuit or a promise certifies quadratic degree on the full row."""
    def __init__(self,width,bit):
        self.width=width
        units=[1<<i for i in range(width)]
        constant=bit(0)
        singles={e:bit(e)^constant for e in units}
        terms={e for e in units if singles[e]}
        if constant:
            terms.add(0)
        self.polar=[0]*width
        for i,j in combinations(range(width),2):
            e,f=units[i],units[j]
            if bit(e^f)^singles[e]^singles[f]^constant:
                terms.add(e^f)
                self.polar[i]^=f
                self.polar[j]^=e
        self.inverse,ker=solver(self.polar)
        if ker or width%2:
            raise ValueError("the named quadratic row has a singular polarization")
        self.terms,self.constant=terms,constant
        self.root=gauss(terms,width)
        if abs(self.root)!=1<<(width//2):
            raise ValueError("unexpected quadratic Gauss sum")

    def dual(self,t):
        y=self.inverse(t)
        return (1 if self.root>0 else -1)*(1-2*(self.constant^binary_phase(self.terms,y)))

    def shift(self,frequency):
        # The polar matrix of the dual is the inverse of the primal one.
        return linear(self.polar,frequency)


class ExceptionalProjectedReader:
    def __init__(self,forward,exceptional,*,regular_bound=None,all_exceptional=False):
        self.forward=forward
        self.width=forward.width
        self.n=1<<self.width
        self.root=isqrt(self.n)
        if self.root*self.root!=self.n:
            raise ValueError("nondegenerate quadratic rows need even width")
        self.named=tuple(dict.fromkeys(exceptional))
        if not self.named or any(not 0<=u<self.n for u in self.named):
            raise ValueError("the registered exceptional addresses are invalid")
        self.rows={}
        # Read the original second-phase entry, before any Walsh clipping.
        for u in self.named:
            self.rows[u]=QuadraticRow(self.width,lambda v,u=u:forward.tables.second(u,v))
        self.complete_exceptional=all_exceptional
        self.regular_bound=regular_bound
        self.reads=forward.reads

    def offsets(self,rho,beta,regular_margin,spectral_floor,rng,failure):
        if 4*len(self.named)*spectral_floor**2>rho:
            raise ValueError("the exceptional search threshold could miss a promised label")
        if self.complete_exceptional:
            offsets=set()
        else:
            offsets=self.forward.offsets(rho,beta,regular_margin,rng,failure/2,ignore=self.rows)
        for u,quadratic in self.rows.items():
            def source(y,random):
                address,sign=self.forward.forward(y)
                return sign*quadratic.dual(y) if address==u else 0
            frequencies=list_scalar(self.width,source,spectral_floor,
                                    failure/(2*len(self.named)),rng,exact=True)
            offsets.update(quadratic.shift(t) for t in frequencies)
        return offsets

    def envelope(self,b,beta,regular_accuracy):
        """Return a bounded normalized correlation response for any requested row displacement."""
        bound=0 if self.complete_exceptional else (self.regular_bound or 1/beta)
        weight=Fraction(bound)**2
        total=weight+len(self.named)
        # Uniform background with mass bound^2, plus one atom per usable exceptional row.
        base_rate=weight.numerator
        atom_rate=weight.denominator
        def weight_at(u):
            return weight+self.n*int(u in self.rows)
        def value(u,random):
            if u in self.rows:
                y=random.getrandbits(self.width)
                where,sign=self.forward.forward(y)
                if where!=u:
                    return 0
                return self.root*sign*self.rows[u].dual(y^b)
            if not bound:
                return 0
            precision=regular_accuracy/(32*ceil(8/beta**2))
            failure=regular_accuracy/(64*max(1,bound))
            row=self.forward.second(u,beta,precision,failure,random)
            val=0
            for t,coeff in row.items():
                where,sign=self.forward.forward(t^b)
                if where==u:
                    val+=sign*coeff
            return max(-bound,min(bound,val))
        def response(shift,random):
            slot=random.randrange(base_rate+len(self.named)*atom_rate)
            if slot<base_rate:
                u=random.getrandbits(self.width)
            else:
                u=self.named[(slot-base_rate)//atom_rate]
            if random.getrandbits(1):
                u^=shift
            v=u^shift
            # Use independent address samples, including when u==v.
            return float(2*value(u,random)*value(v,random)/(weight_at(u)+weight_at(v)))
        return total,response

    def labels(self,projection,rho,beta,regular_margin,spectral_floor,rng,*,failure=Fraction(1,32)):
        offsets=self.offsets(rho,beta,regular_margin,spectral_floor,rng,failure/2)
        result=set()
        for b in sorted(offsets):
            rows,offset=projection(b)
            if not rows:
                result.add((offset,b))
                continue
            total,response=self.envelope(b,beta,regular_margin)
            found=heavy_cosets(rows,float(rho/(2*total)),float(failure/(2*max(1,len(offsets)))),
                               response,rng)
            result.update((z^offset,b) for z in found)
        return result

    def chosen_prefix(self,b,rows,label,beta,regular_accuracy,trials,rng):
        total,response=self.envelope(b,beta,regular_accuracy)
        estimate=0.0
        for _ in range(trials):
            k=rng.getrandbits(len(rows))
            estimate+=character(label,k)*response(combine(rows,k),rng)
        return float(total)*estimate/trials
