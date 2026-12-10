"""Recover even sign changes using only the exact optimized loss of fixed-pin exterior words."""

from collections import Counter
from functools import cache
from itertools import product

import networkx as nx

from physical_sign_gauges_on_fixed_planar_sat_frames import complete_even, transported
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def unordered_banks(pairs):
    """The optimized cost is unchanged by reordering pairs or swapping the two banks."""
    return tuple(sorted((tuple(sorted(pairs[:15])),tuple(sorted(pairs[15:])))))


class BoundedWeightQueries:
    """A fixed-alphabet Lindström matrix, with elimination in descending support order."""

    def __init__(self, count, bound=5):
        self.count = count
        self.bound = bound
        self.radix = 2*bound+1
        if count<1 or bound<1:
            raise ValueError("a nonempty list and a positive weight bound are required")
        dimension = 0
        while True:
            dimension += 1
            length = 1 << dimension
            groups = []
            capacity = 0
            for support in range(1,length):
                weight = 1
                powers = []
                while weight <= 1 << (support.bit_count()-1) and capacity<count:
                    powers.append(weight)
                    capacity += 1
                    weight *= self.radix
                if powers:
                    groups.append((support,powers))
                if capacity==count:
                    break
            if capacity==count:
                break
        self.groups = []
        if length>=count:
            self.rows = [(i,) for i in range(count)]
            return

        self.rows = [[] for _ in range(length)]
        index = 0
        for support,powers in groups:
            evens = [x for x in range(support+1) if x & ~support==0 and x.bit_count()%2==0]
            columns = []
            for power in powers:
                last = evens[power-1]
                live = []
                for x,row in enumerate(self.rows):
                    part = x & support
                    if part<=last and part.bit_count()%2==0:
                        row.append(index)
                        live.append(x)
                columns.append((index,live))
                index += 1
            self.groups.append((support,columns))

    def decode(self, sums):
        if len(sums)!=len(self.rows):
            raise ValueError("one signed sum is needed per matrix row")
        if not self.groups:
            digits = list(sums)
        else:
            length = len(sums)
            residual = [v+self.bound*len(row) for v,row in zip(sums,self.rows,strict=True)]
            digits = [0]*self.count
            for support,columns in reversed(self.groups):
                coefficient = sum((-v if (x&support).bit_count()%2 else v) for x,v in enumerate(residual))
                divisor = length >> support.bit_count()
                packed,remainder = divmod(coefficient,divisor)
                if remainder or packed<0:
                    raise ValueError("the sums violate the signed integer coefficient identity")
                for index,live in columns:
                    packed,digit = divmod(packed,self.radix)
                    digits[index] = digit-self.bound
                    for x in live:
                        residual[x] -= digit
                if packed:
                    raise ValueError("a coefficient exceeds its radix capacity")
            if any(residual):
                raise ValueError("the decoded digits leave a nonzero score")
        if any(abs(v)>self.bound for v in digits):
            raise ValueError("a recovered weight is outside the repeated-degree bound")
        return digits


@cache
def weighing_matrix(count,bound=5):
    return BoundedWeightQueries(count,bound)


def integer_differences(score, baseline, targets, repeats, *, partners=None):
    offset = score(baseline)
    matrix = weighing_matrix(len(targets),10 if partners is not None else 5)
    sums = []
    for row in matrix.rows:
        trial = baseline.copy()
        for i in row:
            trial[targets[i]] ^= 1
            if partners is not None:
                trial[partners[i]] ^= 1
        change = score(trial)-offset
        weight,remainder = divmod(change,repeats)
        if remainder:
            raise ValueError("the optimized change is not a multiple of the registered repetition")
        sums.append(weight)
    return matrix.decode(sums),1+len(matrix.rows)


class OptimizedExteriorReader:
    """All sign and incidence inputs below belong to the publicly known reference file."""

    def __init__(self, template, pins):
        native = template.native
        prices = ObservedFramePrices.received(template)
        rails = [native.mapping[v] for v in native.sites]
        self.names = tuple(map(abs,rails))
        self.pins = dict(pins)
        free_sets = {g:[] for g,mask in enumerate(prices.bundles) if not mask & prices.pinned}
        self.preferred = {}
        for i,rail in enumerate(rails):
            g = prices.site_group[i]
            if g in free_sets:
                v = abs(rail)
                free_sets[g].append(v)
                if len(prices.literal_signs[i])==1:
                    sign, = prices.literal_signs[i]
                    self.preferred[v] = 1 ^ int(rail<0) ^ sign
        self.groups = [tuple(sorted(sites)) for sites in free_sets.values()]
        self.omitted = []
        self.lanes = {}
        for group,sites in free_sets.items():
            mixed = [v for v in sites if v not in self.preferred]
            if len(sites)!=30 or len(mixed)>1:
                raise ValueError("the known template needs at least 29 pure sites per free group")
            omit = mixed[0] if mixed else max(sites)
            self.omitted.append(omit)
            self.lanes[group] = sorted(set(sites)-{omit})
        self.repeats = 2*len(self.groups)+31
        self.star = {}
        graph = nx.Graph()
        weights = Counter()
        for kind,groups,ends,weight in prices.tables:
            if kind==2:
                continue
            weights[groups,unordered_banks(tuple(zip(*ends,strict=True)))] += weight
            if kind:
                continue
            graph.add_edge(*groups)
            left,right = [[abs(rails[site]) for site,_ in end] for end in ends]
            self.star.setdefault(groups[0],tuple(zip(left,right,strict=True)))
            self.star.setdefault(groups[1],tuple(zip(right,left,strict=True)))
        if any(w%self.repeats for w in weights.values()):
            raise ValueError("the optimized stars do not have the registered multiplicities")
        if set(graph)!=set(free_sets) or max(dict(graph.degree()).values())>3:
            raise ValueError("expected an ordinary neighbor at every free vertex of a cubic source")
        colors = nx.coloring.greedy_color(nx.power(graph,2))
        self.classes = [[v for v in sorted(colors) if colors[v]==c] for c in sorted(set(colors.values()))]
        self.base_word = native.complete(prices.section(template.read_pins(pins)))[1]

    def context(self, chosen, lane, pattern):
        frame = dict.fromkeys(self.names,0)
        frame.update(self.pins)
        a,b,other = pattern
        for group in chosen:
            site = self.lanes[group][lane]
            pairs = self.star[group]
            target = next(i for i,(v,_) in enumerate(pairs) if v==site)
            for j,(v,w) in enumerate(pairs):
                if j==target:
                    frame[v],frame[w] = 0,other
                else:
                    frame[v],frame[w] = a,b
        return frame

    def recover(self, score, *, early=True):
        flips = set()
        calls = 0
        contexts = 0
        zeroes = 0
        for color in self.classes:
            for lane in range(29):
                seen = {}
                for pattern in product((0,1),repeat=3):
                    active = [g for g in color if not early or g not in seen]
                    if not active:
                        break
                    frame = self.context(active,lane,pattern)
                    sites = [self.lanes[g][lane] for g in active]
                    slopes,used = integer_differences(score,frame,sites,self.repeats)
                    calls += used
                    contexts += 1
                    for group,delta in zip(active,slopes,strict=True):
                        if not delta:
                            zeroes += 1
                            continue
                        favorable = int(delta<0)
                        if favorable!=seen.setdefault(group,favorable):
                            raise ValueError("the directional sign changed on a declared pure site")
                if len(seen)!=len(color):
                    raise ValueError("the eight pair-bank contexts left a pure direction unseen")
                for group,bit in seen.items():
                    v = self.lanes[group][lane]
                    if bit!=self.preferred[v]:
                        flips.add(v)
        gauge = complete_even(flips,self.groups,self.omitted)
        return transported(self.base_word,gauge),gauge,(calls,contexts,zeroes)
