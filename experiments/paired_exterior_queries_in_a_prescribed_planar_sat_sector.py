"""Learn a passing full SAT word with every optimized query in one specified parity sector."""

from random import Random, SystemRandom

from physical_sign_gauges_on_fixed_planar_sat_frames import canonical, complete_even, transported
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from recovering_planar_sat_signs_from_optimized_exterior_scores import OptimizedExteriorReader, integer_differences


class PrescribedSectorReader(OptimizedExteriorReader):
    def __init__(self, template, pins, parities):
        super().__init__(template,pins)
        if set(parities)!={frozenset(g) for g in self.groups} or any(x not in (0,1) for x in parities.values()):
            raise ValueError("specify one physical parity per entire free bundle")
        self.sector = dict(parities)
        self.by_group = dict(zip(self.lanes,self.groups,strict=True))
        self.last = dict(zip(self.lanes,self.omitted,strict=True))
        self.neighbors = {g:set() for g in self.lanes}
        prices = ObservedFramePrices.received(template)
        for kind,(a,b),_,_ in prices.tables:
            if kind==0:
                self.neighbors[a].add(b)
                self.neighbors[b].add(a)
        self.reference = self.pins.copy()
        for g in self.lanes:
            names = self.by_group[g]
            self.reference.update(dict.fromkeys(names,0))
            self.reference[self.last[g]] = parities[frozenset(names)]
        bits = canonical(template,self.reference)
        _,self.base_word = template.native.complete(prices.section(bits))
        if not self.inside(self.base_word):
            raise ValueError("the chosen reference completion left the prescribed sector")

    def inside(self, word):
        return (all(word[s]==b for s,b in self.pins.items()) and
                all(sum(word[s] for s in g)%2==p for g,p in self.sector.items()))

    @staticmethod
    def install(outside, names, buddy, parity, digits, target=None):
        rest = parity
        for i,v in enumerate(names):
            if v!=buddy:
                bit = (digits >> i) & 1 if v!=target else 0
                outside[v] = bit
                rest ^= bit
        outside[buddy] = rest

    def random_frame(self, rng, color, lane):
        outside = self.pins.copy()
        for g,names in self.by_group.items():
            self.install(outside,names,self.last[g],self.sector[frozenset(names)],rng.getrandbits(30),
                         self.lanes[g][lane] if g in color else None)
        return outside

    def exact_frames(self, color, lane):
        # Each changed ordinary bank sees only its center and ONE neighbor.
        # Different neighbors may reuse the same 29 bits, independently of the center's 28.
        patches = []
        width = 0
        for g in color:
            patch = []
            for v in (g,*sorted(self.neighbors[g])):
                names = self.by_group[v]
                target = self.lanes[g][lane] if v==g else None
                buddy = self.last[v]
                digits = [s for s in names if s!=buddy and s!=target]
                offset = 0 if v==g else 28
                patch.append((target,buddy,digits,self.sector[frozenset(names)],offset))
                width = max(width,offset+len(digits))
            patches.append(patch)
        for entry in range(1 << width):
            outside = self.reference.copy()
            for patch in patches:
                for target,buddy,digits,parity,offset in patch:
                    if target is not None:
                        outside[target] = 0
                    for cursor,site in enumerate(digits,offset):
                        bit = (entry >> cursor) & 1
                        outside[site] = bit
                        parity ^= bit
                    outside[buddy] = parity
            yield outside

    def estimate(self, score, *, samples=4800, seed=None, exact=False):
        if not exact and samples<1:
            raise ValueError("one or more independent contexts are required")
        rng = SystemRandom() if seed is None else Random(seed)
        flips = set()
        calls,tests,zeros = 0,0,0
        for color in self.classes:
            for lane in range(29):
                targets = [self.lanes[g][lane] for g in color]
                buddies = [self.last[g] for g in color]
                totals = [0]*len(targets)
                frames = (self.exact_frames(color,lane) if exact else
                          (self.random_frame(rng,color,lane) for _ in range(samples)))
                for outside in frames:
                    weights,used = integer_differences(score,outside,targets,self.repeats,partners=buddies)
                    calls += used
                    tests += len(targets)
                    zeros += weights.count(0)
                    for i,w in enumerate(weights):
                        totals[i] += w
                for v,total in zip(targets,totals,strict=True):
                    if (total<0)!=self.preferred[v]:
                        flips.add(v)
        inferred = complete_even(flips,self.groups,self.omitted)
        full = transported(self.base_word,inferred)
        if not self.inside(full):
            raise AssertionError("an even group translation changed an observed pin or parity")
        return full,inferred,(calls,tests,zeros)
