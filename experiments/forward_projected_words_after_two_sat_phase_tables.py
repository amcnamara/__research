"""List projected two-phase outcomes without an inverse or a table of first-row fibers."""
from collections import Counter
from fractions import Fraction
from math import ceil, log

from estimating_fourier_agreement_from_paired_signed_star_queries import heavy_cosets
from listing_two_phase_words_with_conditional_walsh_queries import ConditionalPhaseLists, soft
from quantum_source_fingerprint import fwht


def image(word, rows):
    return sum(((row & word).bit_count() % 2) << j for j, row in enumerate(rows))


class ForwardProjectedRows:
    """An exact clipped-row callback may implement a proved specialization on the received input."""
    def __init__(self, width, first_bit, second_bit, *, clipped_row=None):
        self.width = width
        self.size = 1 << width
        self.first_bit = first_bit
        self.tables = ConditionalPhaseLists(width, first_bit, second_bit)
        self.clipped_row = clipped_row
        self.first = {}
        self.exact_clipped = {}
        self.reads = Counter()

    def forward(self, y):
        if y not in self.first:
            base = self.first_bit(0, y)
            p = sum((self.first_bit(1 << i, y) ^ base) << i for i in range(self.width))
            self.first[y] = (p, 1-2*base)
            self.reads["named first bits"] += self.width+1
        return self.first[y]

    def second(self, u, beta, precision, failure, rng):
        key = (u, beta)
        if key in self.exact_clipped:
            return self.exact_clipped[key]
        self.reads["second row calls"] += 1
        # Each exact fallback has a polynomial budget in the supplied cut and confidence.
        budget = ceil(32*log(16*(self.width+1)/failure)/(beta/2)**4)
        if self.clipped_row is None and self.size <= budget:
            spectrum = self.tables.full_row(False, u)
            result = {t:soft(val, beta) for t,val in spectrum.items() if abs(val)>beta}
        elif self.clipped_row is not None:
            result = self.clipped_row(u, beta)
        else:
            # Cache only exact rows; the outer correlation uses independent replies.
            estimates = self.tables.row(False, u, beta/2, precision, failure, rng)
            return {t:soft(val, beta) for t,val in estimates.items() if abs(val)>beta}
        if len(result)>ceil(1/beta**2) or sum(map(abs,result.values()))>1/beta:
            raise ValueError("the declared clipped row exceeds its Parseval bounds")
        self.exact_clipped[key] = result
        return result

    def offsets(self, rho, cutoff, margin, rng, failure, *, ignore=()):
        trials = ceil(log(4/(rho*failure))/margin**2)
        offsets = set()
        anchors = range(self.size) if self.size<=trials else (
            rng.getrandbits(self.width) for _ in range(trials))
        list_failure = failure/(4*trials)
        for y in anchors:
            u,_ = self.forward(y)
            if u in ignore:
                continue
            # On sampled rows, keep the wider half-cut list so a near-boundary hit survives.
            if self.clipped_row is None and self.size>ceil(32*log(16*(self.width+1)/list_failure)/(cutoff/2)**4):
                estimates = self.tables.row(False,u,cutoff/2,cutoff/8,list_failure,rng)
                offsets.update(y^t for t,val in estimates.items() if abs(val)>=cutoff/2)
            else:
                offsets.update(y^t for t in self.second(u,cutoff,cutoff/8,list_failure,rng))
        return offsets

    def labels(self, projection, rho, cutoff, margin, rng, *, failure=Fraction(1,32),
               bound=None, force_prefix=False):
        """margin lower-bounds the post-cut slice norm of each desired label; bound controls a cell."""
        if not 0<rho<=1 or not 0<cutoff<1 or not 0<margin<=1 or not 0<failure<1:
            raise ValueError("invalid certified read parameters")
        bound = 1/cutoff if bound is None else bound
        if not margin<=bound<=1/cutoff:
            raise ValueError("incompatible magnitude and slice bounds")
        offsets = self.offsets(rho,cutoff,margin,rng,failure)
        answers = set()
        budget_per_eval = margin/(64*max(1,bound))
        cap = ceil(8/cutoff**2)
        precision = margin/(32*cap)
        for b in sorted(offsets):
            rows, offset = projection(b)
            if any(not 0<=row<self.size for row in rows):
                raise ValueError("a projection row exceeds the registered address width")
            if not 0<=offset<1<<len(rows):
                raise ValueError("the affine offset exceeds its output coordinates")
            if not rows:
                answers.add((offset,b))
                continue
            def chosen(u,random):
                self.reads["effective calls"] += 1
                total = Fraction()
                for t, coeff in self.second(u,cutoff,precision,budget_per_eval,random).items():
                    v, sign = self.forward(t^b)
                    if v==u:
                        total += sign*coeff
                return max(-bound,min(bound,total))/bound
            mass = (3*margin/(4*bound))**2
            local_fail = failure/(4*max(1,len(offsets)))
            exact = (self.clipped_row is not None or
                     self.size<=ceil(32*log(16*(self.width+1)/budget_per_eval)/(cutoff/2)**4))
            direct_cost = ceil(32*log(8*(len(rows)+1)/local_fail)/mass**2)
            if exact and self.size<=direct_cost and not force_prefix:
                moments = Counter()
                for a,v in enumerate(fwht(chosen(u,rng) for u in range(self.size))):
                    moments[image(a,rows)] += Fraction(v,self.size)**2
                candidates = [z for z,val in moments.items() if val>=mass]
                self.reads["direct output transforms"] += 1
            else:
                def pair(shift,random):
                    u=random.getrandbits(self.width)
                    return float(chosen(u,random)*chosen(u^shift,random))
                candidates=heavy_cosets(rows,float(mass),float(local_fail),pair,rng)
                self.reads["sampled output transforms"] += 1
            answers.update((z^offset,b) for z in candidates)
        return answers
