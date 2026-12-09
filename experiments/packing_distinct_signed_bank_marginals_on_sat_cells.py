"""Pack different conditional shell laws and lift them through the received signed sections."""

from bisect import bisect_right
from collections import Counter,defaultdict
from fractions import Fraction
from functools import cache
from itertools import accumulate

from finite_packing_of_shared_bank_sat_words import budget,cheapest_typed_patterns,restricted
from received_opposed_shared_bank_sat_sections import OpposedBankWords
from received_shared_sites_on_three_parallel_sat_cells import weighted_choice
from verified_opposed_sat_bank_price_tables import price_tables


def conditional_data(rows,sizes):
    if (len(rows) != len(sizes) or not sizes or min(sizes)<1
            or any(len(w)!=16 or min(w)<0 for w in rows) or len({sum(w) for w in rows})!=1
            or not sum(rows[0])):
        raise ValueError("all conditional marginals must share one positive total")
    layers = [tuple(16*j+z for z,w in enumerate(row) if w)
              for j,(row,size) in enumerate(zip(rows,sizes,strict=True)) for _ in range(size)]
    caps = tuple(size*w for row,size in zip(rows,sizes,strict=True) for w in row)
    return layers,caps


def residual_diagonals(rows,sizes):
    """A common quantile couples the residual shell of each type at exactly its mass."""
    total, = {sum(row) for row in rows}
    ends = [tuple(accumulate(row)) for row in rows]
    cuts = sorted({Fraction(),Fraction(total)} | {v for row in ends for v in row})
    result = {}
    for lo,hi in zip(cuts,cuts[1:]):
        t = tuple(16*j+bisect_right(end,lo) for j,(end,n) in enumerate(zip(ends,sizes,strict=True)) for _ in range(n))
        result[t] = result.get(t,Fraction())+hi-lo
    return result


def verify_mixed(rows,sizes,prices,used):
    layers,caps = conditional_data(rows,sizes)
    n = sum(sizes)
    if len(prices)!=len(caps) or min(prices)<0:
        raise ValueError("invalid conditional dual prices")
    if any(v<1 for v,_ in cheapest_typed_patterns(prices,layers,budget(n))):
        raise ValueError("a feasible typed word is underpriced")
    consumed = [Fraction() for _ in caps]
    for t,w in used.items():
        if (w<=0 or len(t)!=n or sum(z%16 for z in t)>budget(n)
                or any(z not in support for z,support in zip(t,layers,strict=True))):
            raise ValueError("a packed word has the wrong type, mass or native cost")
        for z,m in Counter(t).items():
            consumed[z] += w*m
    if any(x>c for x,c in zip(consumed,caps,strict=True)):
        raise ValueError("an individual type's marginal was overused")
    upper = sum(c*y for c,y in zip(caps,prices,strict=True))
    if upper != sum(used.values()):
        raise ValueError("the typed rational dual and primal have unequal costs")
    return upper,tuple(prices),used


@cache
def typed_packing(rows,sizes,force_exact=False):
    layers,caps = conditional_data(rows,sizes)
    n = sum(sizes)
    cap = budget(n)
    if sum(max(g)%16 for g in layers)<=cap:
        return verify_mixed(rows,sizes,(Fraction(1,n),)*len(caps),residual_diagonals(rows,sizes))
    cheapest = tuple(min(g) for g in layers)
    if sum(z%16 for z in cheapest)>cap:
        return verify_mixed(rows,sizes,(0,)*len(caps),{})
    patterns = {cheapest}
    exact = force_exact
    while True:
        prices,used = restricted(caps,1,sorted(patterns),exact)
        fresh = {t for v,t in cheapest_typed_patterns(prices,layers,cap) if v<1}-patterns
        if fresh:
            patterns.update(fresh)
            continue
        try:
            return verify_mixed(rows,sizes,prices,used)
        except ValueError:
            if exact:
                raise
            exact = True


def complete_mixed_law(rows,sizes,packing):
    value,_,used = packing
    residual = [list(map(Fraction,w)) for w in rows]
    for t,w in used.items():
        for code,m in Counter(t).items():
            j,z = divmod(code,16)
            residual[j][z] -= w*m/sizes[j]
    if any(min(row)<0 or sum(row)!=sum(rows[0])-value for row in residual):
        raise ValueError("incompatible residual type marginals")
    extra = residual_diagonals(residual,sizes)
    if any(sum(z%16 for z in t)<=budget(sum(sizes)) for t in extra):
        raise ValueError("unused feasible passing mass")
    law = dict(used)
    law.update(extra)
    if sum(law.values())!=sum(rows[0]):
        raise ValueError("incomplete typed coupling")
    return law


@cache
def checked_packing(rows,sizes):
    candidate=price_tables()[0].get((rows,sizes))
    if candidate is None:
        return typed_packing(rows,sizes)
    return verify_mixed(rows,sizes,*candidate)


class MixedSignedBankWords(OpposedBankWords):
    def best_probability(self):
        return sum(Fraction(m,2**29)*checked_packing(self.counts(key),self.sizes)[0]
                   for key,m in self.common_counts.items())

    def conditional_law(self,shared):
        w = tuple((shared^delta).bit_count() for delta,_ in self.types)
        rows = self.counts(w)
        return complete_mixed_law(rows,self.sizes,checked_packing(rows,self.sizes))

    def lift(self,shared,pattern,rng):
        shells = [0]*len(self.cells)
        by_type = defaultdict(list)
        for code in pattern:
            kind,z = divmod(code,16)
            by_type[kind].append(z)
        if set(by_type) != set(range(len(self.types))):
            raise ValueError("the shell pattern omits a received type")
        for k,members in enumerate(self.members):
            zs = by_type[k]
            rng.shuffle(zs)
            for i,z in zip(members,zs,strict=True):
                shells[i] = z
        return self.fill(shared,shells,rng)

    def draw(self,rng):
        shared = rng.randrange(1<<15)
        pattern = weighted_choice(self.conditional_law(shared),rng)
        return self.lift(shared,pattern,rng)
