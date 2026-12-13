"""Two untouched names on the calibrated three-cycle prism, with no count oracle."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors


def swap(bounds):
    lo,hi = bounds
    return 1-hi,1-lo


@dataclass(frozen=True)
class MarkerBounds:
    """All endpoints here refer to marked-edge membership, before inversion."""

    kind: str
    activity: tuple
    degree: tuple
    coarse: tuple
    refined: tuple
    cells: int

    def coin(self,model):
        """Hand off to signed_coin with the corresponding calibrated receiver."""
        return signed_coin(self,model.inverted,model.law.N,model.law.q)


@dataclass(frozen=True)
class PairCoin:
    """The output law on two bits. error bounds total variation including heat."""

    ones: int
    bits: int
    error: F

    def probability(self):
        return F(self.ones,1<<self.bits)

    def draw(self,rng):
        z = int(rng.getrandbits(self.bits) < self.ones)
        a = rng.getrandbits(1)
        return a,a^z


def signed_coin(bounds,inverted,n,q):
    bits = 12*bounds.cells+12
    if not 0 < q < F(1,1<<(n+bits)):
        raise ValueError("temperature outside the calibrated cold regime")
    lo,hi = swap(bounds.refined) if inverted else bounds.refined
    ones = (lo+hi)*(1<<(bits-1))
    return PairCoin(ones.numerator//ones.denominator,bits,(hi-lo)/2+F(2,1<<bits))


def estimate(model):
    """A ReceivedJoin supplies all data, including the physical sign and power."""
    b = marker_bounds(model.triples,model.marker)
    return b,b.coin(model)


def marker_bounds(triples,marker):
    """Tractable even if the exact leaf/twin reduction fails on the flag graph."""
    f = RotationFactors(triples,marker)
    w = {i:F(b,a) for i,(a,b) in f.weights.items()}
    neighbors = {i:set() for i in w}
    for i,j in f.edges:
        if w[i] and w[j]:
            neighbors[i].add(j)
            neighbors[j].add(i)
    ids,states = f.tables[f.at]
    marked = [(s,len(rs)) for s,rs in states.items() if any(marker in r for r in rs)]
    ports = tuple(dict.fromkeys(ids))
    outside = {i:neighbors[i].difference(ports) for i in ports}

    def result(kind,r,s=None):
        return MarkerBounds(kind,tuple(w[i] for i in ports),
                            tuple(len(outside[i]) for i in ports),r,
                            r if s is None else s,len(f.blocks))

    def exact(kind,p):
        return result(kind,(F(p),F(p)))

    if not marked:
        return exact("incompatible",0)
    (state,multiplicity), = marked
    if not ids:
        return exact("private",F(1,multiplicity))

    def minimum(i):
        return w[i]/prod(1+w[j] for j in neighbors[i].difference(ports))

    lo = {i:minimum(i) for i in ports}
    # For each external neighbor bound its occupied odds after deleting all ports.
    # Even a single positive neighbor makes the upper bound strictly smaller.
    hi = {i:w[i]/(1+max((minimum(j) for j in outside[i]),default=0)) for i in ports}

    if len(ports)==1:
        i, = ports
        def interval(upper):
            bounds = lo[i]/(1+lo[i]),upper[i]/(1+upper[i])
            return tuple(p/multiplicity for p in (bounds if state[0] else swap(bounds)))
        kind = "single" if len(ids)==1 else "merged"
        return result(kind+str(state[0]),interval(w),interval(hi))

    if not any(state):
        lower = sum(lo.values())
        def interval(upper):
            return 1/(1+sum(upper[i] for i in ids)),1/(1+lower)
        return result("00",interval(w),interval(hi))

    i,j = ids if state[0] else ids[::-1]
    def interval(upper):
        return lo[i]/(1+lo[i]+upper[j]),upper[i]/(1+upper[i]+lo[j])
    return result("one",interval(w),interval(hi))
