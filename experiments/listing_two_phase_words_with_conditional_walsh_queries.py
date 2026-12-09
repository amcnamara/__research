"""Ordinary chosen-row list decoding for two consecutive Boolean phase tables."""

from collections import Counter
from fractions import Fraction
from math import ceil, log

from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from quantum_source_fingerprint import character, fwht


def soft(value,cut):
    return max(value-cut,0)-max(-value-cut,0)


def list_scalar(width,query,threshold,failure,rng,*,exact,force_sample=False):
    """List heavy coefficients of the mean of independent replies in [-1,1]."""
    if not 0<threshold<=1 or not 0<failure<1:
        raise ValueError("invalid list threshold or confidence")
    size=1<<width
    direct_budget=ceil(32*log(8*(width+1)/failure)/threshold**4)
    if exact and size<=direct_budget and not force_sample:
        return [w for w,c in enumerate(fwht(query(i,rng) for i in range(size)))
                if abs(c)>=size*threshold]
    def pair(shift,random):
        x=random.getrandbits(width)
        return query(x,random)*query(x^shift,random)
    return heavy_cosets([1<<i for i in range(width)],threshold**2,failure,pair,rng)


class ConditionalPhaseLists:
    """Optional exact sparse rows must be computed from the input and obey both declared l1 bounds."""
    def __init__(self,width,first,second,*,sparse_rows=None,l1_bounds=None):
        if width<1:
            raise ValueError("each address half needs at least one bit")
        self.width=width
        self.size=1<<width
        self.first=first
        self.second=second
        if (sparse_rows is None)!=(l1_bounds is None):
            raise ValueError("declared exact rows require both l1 bounds")
        self.sparse_rows=sparse_rows
        self.bounds=l1_bounds
        self.cached={}
        self.reads=Counter()

    def sign(self,first,index,address):
        self.reads["first entries" if first else "second entries"]+=1
        bit=self.first(address,index) if first else self.second(index,address)
        return 1-2*bit

    def coefficient(self,first,index,freq,error,fail,rng):
        trials=ceil(2*log(2/fail)/error**2)
        if self.size<=trials:
            return Fraction(sum(self.sign(first,index,z)*character(z,freq)
                                for z in range(self.size)),self.size)
        total=0
        for _ in range(trials):
            z=rng.getrandbits(self.width)
            total+=self.sign(first,index,z)*character(z,freq)
        return Fraction(total,trials)

    def full_row(self,first,index):
        key=(first,index)
        if key not in self.cached:
            self.reads["exact row evaluations"]+=1
            if self.sparse_rows is None:
                spectrum=fwht(self.sign(first,index,z) for z in range(self.size))
                self.cached[key]={j:Fraction(v,self.size) for j,v in enumerate(spectrum) if v}
            else:
                row=self.sparse_rows(first,index)
                if sum(map(abs,row.values()))>self.bounds[0 if first else 1]:
                    raise ValueError("the literal row exceeds its registered l1 bound")
                self.cached[key]=row
        return self.cached[key]

    def row(self,first,index,cut,error,fail,rng):
        limit=ceil(32*log(8*(self.width+1)/fail)/cut**4)
        if self.sparse_rows is not None or self.size<=limit:
            return self.full_row(first,index)
        t=list_scalar(self.width,lambda x,_:self.sign(first,index,x),cut,fail/2,rng,exact=True)
        if len(t)>ceil(2/cut**2):
            return {}
        return {j:self.coefficient(first,index,j,error,fail/(2*max(1,len(t))),rng) for j in t}

    def candidates(self,delta,rng,*,alpha=None,failure=Fraction(1,32),sparse_side="first"):
        if not 0<delta<=1 or not 0<failure<1:
            raise ValueError("invalid output amplitude or failure probability")
        if self.sparse_rows is None:
            if alpha is None or not 0<alpha<=1:
                raise ValueError("the general reader needs the first-row cutoff")
            if sparse_side not in ("first","second"):
                raise ValueError("the tail must belong to one of the two received tables")
            beta=alpha*delta/8
            first_cut,second_cut=(alpha,beta) if sparse_side=="first" else (beta,alpha)
            bound=1/second_cut
            hit=first_cut*delta/2
            max_first=ceil(8/first_cut**2)
            max_second=ceil(8/second_cut**2)
        else:
            first_bound,bound=self.bounds
            hit=delta/first_bound
            first_cut=second_cut=Fraction(1)
            max_first=max_second=1  # exact row evaluators have zero failure
        draws=ceil(log(4/(failure*delta**2))/hit)
        anchors=range(self.size) if self.size<=draws else (rng.getrandbits(self.width) for _ in range(draws))
        local_fail=failure/(16*draws*(1+max_first))
        offsets=set()
        for y in anchors:
            gs=self.row(True,y,first_cut/2,first_cut/16,local_fail,rng)
            for u,gv in gs.items():
                if self.sparse_rows is None and abs(gv)<first_cut/2:
                    continue
                ds=self.row(False,u,second_cut/2,second_cut/16,local_fail,rng)
                offsets.update(y^t for t,dv in ds.items()
                               if self.sparse_rows is not None or abs(dv)>=second_cut/2)
        # For stochastic lists an actual heavy coefficient has margin over each cut/2.
        result=set()
        for b in sorted(offsets):
            def selected(u,random):
                self.reads["effective addresses"]+=1
                if self.sparse_rows is not None:
                    d=self.full_row(False,u)
                    value=sum(v*self.full_row(True,t^b).get(u,0) for t,v in d.items())
                    return Fraction(value)/bound
                # The final list sees the mean of fresh, independently estimated bounded values.
                entry_error=delta/(128*max_second)
                entry_fail=delta/(128*bound)
                d=self.row(False,u,second_cut/2,entry_error,entry_fail/2,random)
                value=Fraction()
                for t,w in d.items():
                    dv=soft(w,second_cut)
                    if not dv:
                        continue
                    y=t^b
                    if (True,y) in self.cached:
                        g=self.cached[True,y].get(u,0)
                    else:
                        g=self.coefficient(True,y,u,entry_error,entry_fail/(2*max_second),random)
                    value+=dv*soft(g,first_cut)
                return max(-bound,min(bound,value))/bound
            # The generic evaluator may be randomized even on a small output space.
            # If a complete first and second row is cheaper than the sampling budgets,
            # populate them on demand so the exact enumeration below is legitimate.
            exact=self.sparse_rows is not None
            if not exact and self.size <= min(1/first_cut,1/second_cut):
                for i in range(self.size):
                    self.full_row(True,i)
                    self.full_row(False,i)
                exact=True
            threshold=delta/bound if self.sparse_rows is not None else delta/(2*bound)
            aa=list_scalar(self.width,selected,threshold,failure/(4*max(1,len(offsets))),rng,exact=exact)
            result.update((a,b) for a in aa)
        return result
