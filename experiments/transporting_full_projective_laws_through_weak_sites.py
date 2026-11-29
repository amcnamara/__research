"""Exact projective defect correction around a computed center and an explicitly weighted weak law."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cached_property
from random import SystemRandom

from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource, inner_tables
from passive_packet_perfect_sample import coin, weighted_index
from sampled_cayley_shifts_for_noisy_projective_ports import GlobalPortDecoder
from sampling_signed_projective_line_quartets import COLD
from winding_at_signed_five_row_junctions import complete_source_word, floor_log2


class WeakProjectiveSites:
    def __init__(self, geometry, signs, center, ratio, weak=None):
        self.g,self.signs,self.center,self.ratio = geometry,signs,center,Q(ratio)
        if not 0<self.ratio<1:
            raise ValueError("the cold weak-site comparison requires odds strictly between zero and one")
        if type(signs) is not int or not 0<=signs<1<<len(geometry.lines):
            raise ValueError("a binary sign is required on each projective line")
        self.errors = geometry.syndrome(center)^signs
        self.degrees = [(self.errors&star).bit_count() for star in geometry.stars]
        n = geometry.order
        ordered = sorted(range(1,n),key=lambda a:(-self.degrees[a],a))
        if weak is None:
            k = min(range(n//4),key=lambda j:j+self.degrees[ordered[j]])
            weak = ordered[:k]
        self.weak = tuple(sorted(weak))
        if len(set(self.weak))!=len(self.weak) or not set(self.weak)<=set(ordered) or 4*len(self.weak)>=n:
            raise ValueError("weak sites must be distinct points of total size strictly below N/4")
        weak_set = set(self.weak)
        self.strong = tuple(a for a in range(1,n) if a not in weak_set)
        self.outside_degree = max(self.degrees[a] for a in self.strong)
        self.slope6 = n-12*(self.outside_degree+len(self.weak))
        if self.slope6<=0:
            raise ValueError("outside incidence and weak-site count leave no positive defect price")
        bits = floor_log2(1/self.ratio)*self.slope6//6
        if bits<geometry.points:
            bits = floor_log2(1/self.ratio**self.slope6)//6
        self.den = 1 << min(geometry.points,bits)
        self.sum_free = all((a^b) not in weak_set for j,a in enumerate(self.weak) for b in self.weak[j+1:])

    def loss(self,word):
        return (self.g.syndrome(word)^self.signs).bit_count()

    def contains_only_weak(self, mask):
        return mask>=0 and not mask & ~self.weak_mask

    @cached_property
    def weak_mask(self):
        return sum(1 << (a-1) for a in self.weak)

    def pair_sign(self,i,j):
        a,b = self.weak[i],self.weak[j]
        return 1-2*(self.errors>>self.g.line_index(a,b)&1)

    def switch(self):
        if not self.sum_free:
            return None
        k=len(self.weak)
        for sign in (1,-1):
            gauge = [1]+[sign*self.pair_sign(0,j) for j in range(1,k)] if k else []
            if all(gauge[i]*gauge[j]*self.pair_sign(i,j)==sign for i in range(k) for j in range(i+1,k)):
                flips = sum(int(b<0) << (a-1) for a,b in zip(self.weak,gauge))
                return flips,sign
        return None

    def _owns(self,mask):
        size = mask.bit_count()
        return all((size,mask)<=((mask^c).bit_count(),mask^c) for c in self.g.linear)

    def try_transport(self, weak_mask,rng):
        if not self.contains_only_weak(weak_mask):
            raise ValueError("the weak sampler must return a subset of the measured weak sites")
        outside = sum((rng.randrange(self.den+1)==0) << (a-1) for a in self.strong)
        combined = weak_mask^outside
        candidate = self.center^combined
        if outside:
            if not self._owns(combined):
                return None
            price = self.loss(candidate)-self.loss(self.center^weak_mask)
            assert 6*price>=self.slope6*outside.bit_count()
            if not coin(self.ratio**price*self.den**outside.bit_count(),rng):
                return None
        return candidate^rng.choice(self.g.linear)

    def sample_with(self,weak_draw,rng):
        while True:
            word = self.try_transport(weak_draw(rng),rng)
            if word is not None:
                return word

    @cached_property
    def outside_tail(self):
        return (1+Q(1,self.den))**len(self.strong)-1

    @cached_property
    def weak_law(self):
        return WeakEnergyTable(self)

    def relative_orbit_sum(self, epsilon, weak_law=None):
        epsilon=Q(epsilon)
        if not 0<epsilon<=1:
            raise ValueError("relative tolerance must belong to (0,1]")
        law=self.weak_law if weak_law is None else weak_law
        if self.outside_tail<=epsilon/3:
            return law.relative_sum(epsilon/3)
        free = [a for a in range(1,self.g.order) if a&(a-1)]
        syn = self.signs
        hist=Counter()
        for i in range(1<<len(free)):
            if i:
                a=free[(i&-i).bit_length()-1]
                syn ^= self.g.stars[a]
            hist[syn.bit_count()] += 1
        return sum(n*self.ratio**(e-law.minimum) for e,n in hist.items())


class WeakEnergyTable:
    """Count by (cardinality, linear field) and unrank actual weak assignments at fixed energy."""
    def __init__(self, model):
        self.model = model
        self.sites = model.weak
        k=len(self.sites)
        self.bins=defaultdict(list)
        self.suffix=None
        switched=model.switch()
        if switched is not None:
            self.gauge,pair = switched
            syndrome=model.g.syndrome(model.center^self.gauge)^model.signs
            baseline=syndrome.bit_count()
            self.margins=[model.g.order//2-1-2*(syndrome&model.g.stars[a]).bit_count() for a in self.sites]
            self.suffix=[None]*(k+1)
            self.suffix[k]={(0,0):1}
            for i in range(k-1,-1,-1):
                rest=self.suffix[i+1]
                counts=Counter(rest)
                for (t,q),n in rest.items():
                    counts[t+1,q+self.margins[i]]+=n
                self.suffix[i]=counts
            for (t,q),n in self.suffix[0].items():
                self.bins[baseline+q-pair*t*(t-1)].append(((t,q),n))
        elif k<=2*(model.g.order.bit_length()-1):
            mask=0
            for j in range(1<<k):
                if j:
                    mask ^= 1 << (self.sites[(j&-j).bit_length()-1]-1)
                self.bins[model.loss(model.center^mask)].append((mask,1))
        else:
            raise ValueError("no polynomial exact weak law is certified for this residual")
        self.levels=sorted(self.bins)
        self.counts=[sum(c for _,c in self.bins[e]) for e in self.levels]
        self.minimum=self.levels[0]
        self.higher_count=sum(self.counts[1:])
        assert sum(self.counts)==1<<k

    def _word(self,energy,rng):
        states=self.bins[energy]
        index = 0 if rng is None else weighted_index([n for _,n in states],rng)
        state=states[index][0]
        if self.suffix is None:
            return state
        t,q=state
        mask=self.gauge
        for i,a in enumerate(self.sites):
            rest=self.suffix[i+1]
            zero=rest.get((t,q),0)
            one=rest.get((t-1,q-self.margins[i]),0)
            choose_one = not zero if rng is None else rng.randrange(zero+one)>=zero
            if choose_one:
                mask ^= 1 << (a-1)
                q-=self.margins[i]
                t-=1
        assert (t,q)==(0,0)
        return mask

    @cached_property
    def integer_weights(self):
        a,b=self.model.ratio.as_integer_ratio()
        return [n*a**(e-self.minimum)*b**(self.levels[-1]-e) for e,n in zip(self.levels,self.counts)]

    def sample(self,rng):
        if not self.higher_count:
            return self._word(self.minimum,rng)
        base_gap=1
        hot_mass=self.higher_count*self.model.ratio
        if hot_mass>self.counts[0]:
            base_gap=self.levels[1]-self.minimum
            hot_mass=self.higher_count*self.model.ratio**base_gap
        if hot_mass<=self.counts[0]:
            while coin(hot_mass/(self.counts[0]+hot_mass),rng):
                j=1+weighted_index(self.counts[1:],rng)
                if all(coin(self.model.ratio,rng) for _ in range(self.levels[j]-self.minimum-base_gap)):
                    return self._word(self.levels[j],rng)
            return self._word(self.minimum,rng)
        return self._word(self.levels[weighted_index(self.integer_weights,rng)],rng)

    def minimum_mask(self):
        return self._word(self.minimum,None)

    def relative_sum(self,epsilon):
        if self.higher_count*self.model.ratio<=epsilon*self.counts[0]:
            return Q(self.counts[0])
        if self.higher_count*self.model.ratio**(self.levels[1]-self.minimum)<=epsilon*self.counts[0]:
            return Q(self.counts[0])
        return Q(sum(self.integer_weights),self.model.ratio.denominator**(self.levels[-1]-self.minimum))


def measured_model(geometry,signs,ratio,*,require_pairs=False):
    """Try measured degree cuts around a local word, then the global-error decoder."""
    decoder=GlobalPortDecoder(geometry,signs)
    n=geometry.order
    candidates=[]
    def test(center):
        errors=geometry.syndrome(center)^signs
        high=[a for a in range(1,n) if 32*(errors&geometry.stars[a]).bit_count()>n]
        for cut in (high,None):
            try:
                model=WeakProjectiveSites(geometry,signs,center,ratio,cut)
            except ValueError:
                continue
            if require_pairs and not model.sum_free:
                continue
            usable=(require_pairs or len(model.weak)<=2*(n.bit_length()-1)
                    or model.switch() is not None)
            candidates.append((model.slope6,model))
            if usable and 4*model.slope6>=n:
                return model
        return None
    seed=decoder.descend(0)
    model=test(seed)
    if model is not None:
        return model
    result=decoder.solve()
    if result.word!=seed:
        model=test(decoder.descend(result.word))
        if model is not None:
            return model
    if not candidates:
        raise ValueError("no measured weak set meets the requested defect and pair conditions")
    return max(candidates,key=lambda entry:entry[0])[1]


class WeakJoinedGenerator:
    def __init__(self,source,t=COLD):
        self.source,self.t=source,Q(t)
        _,self.slices,self.transfer=inner_tables(source.decorated,self.t)
        self.model=None if self.t==1 else measured_model(source.geometry,source.signs,self.transfer.ratio)

    @classmethod
    def from_printed(cls,printed,t=COLD):
        return cls(ProjectivePortSource.from_printed(printed),t)

    def minimum_word(self):
        model=self.model
        if model is None:
            model=measured_model(self.source.geometry,self.source.signs,Q(1,2))
        return self.source.complete_at_ports(model.center^model.weak_law.minimum_mask())

    def sample_exact(self,rng=None):
        rng=SystemRandom() if rng is None else rng
        if self.model is None:
            ports=rng.getrandbits(self.source.geometry.points)
        else:
            ports=self.model.sample_with(self.model.weak_law.sample,rng)
        points=self.source._sources(ports,rng,self.slices)
        return self.source._output(complete_source_word(self.source.rows,self.source.decorated,self.t,points,rng))

    def partition_factors(self,epsilon):
        if not 0<Q(epsilon)<=1:
            raise ValueError("relative tolerance must belong to (0,1]")
        g=self.source.geometry
        if self.model is None:
            return ((2 << g.points,1),(self.transfer.fixed_anchor[0],len(g.lines)))
        mass=self.model.relative_orbit_sum(epsilon)
        return ((2*g.order*mass,1),(self.transfer.fixed_anchor[0],len(g.lines)),
                (self.model.ratio,self.model.weak_law.minimum))

    def relative_partition(self,epsilon):
        total=Q(1)
        for base,power in self.partition_factors(epsilon):
            total*=base**power
        return total
