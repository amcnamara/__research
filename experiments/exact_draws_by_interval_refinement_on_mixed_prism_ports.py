"""Unbiased mixed pair-table draws on a supplied graph by outward-rounded ratio intervals."""

from dataclasses import dataclass
from fractions import Fraction as F

from mixed_signed_prism_block_ratios import ProjectedPairLaw, condition


@dataclass
class Work:
    nodes: int = 0
    levels: int = 0
    coins: int = 0
    refinements: int = 0
    hot_proposals: int = 0
    collisions: int = 0


def _children(v,active,incident,k):
    """Telescope by incidence even for an unfused list with repeated neighbors."""
    env = active.copy()
    del env[v]
    for j,(u,(a,b,c,d)) in enumerate(incident):
        if j != k:
            env[u] *= d/c if j < k else b/a
    return env


def _image(table,x):
    a,b,c,d = table
    return (c+d*x)/(a+b*x)


def _round(low,high,levels):
    # Clip only outwards. The local error is at most 2*2^(-2*levels-12).
    scale = 1 << (2*levels+12)
    return F((low*scale)//1,scale), F(-((-high*scale)//1),scale)


def interval(v,active,neighbors,levels,work):
    """Prepared rational activities, incident (neighbor, table) rows and integer level budget."""
    work.nodes += 1
    lam = active[v]
    if not lam:
        return F(0),F(0)
    incident = [(u,t) for u,t in neighbors[v] if u in active]
    d = len(incident)
    if not d:
        return lam,lam
    charge = max(1,(d-1).bit_length())
    if levels < charge:
        return F(0),lam*F(2,3)**d
    low = high = lam
    for k,(u,table) in enumerate(incident):
        env = _children(v,active,incident,k)
        left,right = interval(u,env,neighbors,levels-charge,work)
        lo,hi = sorted((_image(table,left),_image(table,right)))
        low *= lo
        high *= hi
    return _round(low,high,levels)


def decide(prefix,places,low,high):
    """All completions of this fair prefix give the returned bit, or refinement is needed."""
    scale = 1 << places
    if (prefix+1)*(1+low) <= scale*low:
        return 1
    if prefix*(1+high) >= scale*high:
        return 0
    return None


def bit(v,active,neighbors,rng,work):
    level = prefix = used = 0
    while True:
        low,high = interval(v,active,neighbors,level,work)
        places = 2*level+12
        new = places-used
        prefix = (prefix << new) | rng.getrandbits(new)
        used = places
        work.coins += new
        result = decide(prefix,places,low,high)
        if result is not None:
            work.levels = max(work.levels,level)
            return result
        level += 1
        work.refinements += 1


class ExactPairs(ProjectedPairLaw):
    """Accept the same rational tables and signed pins as ProjectedPairLaw."""

    def __init__(self,weights,edges,pins=()):
        super().__init__(weights,edges,pins)
        self.neighbors = {v:tuple(adj.items()) for v,adj in self.pairs.items()}

    def draw_exact(self,rng,work=None):
        if not self.scale:
            raise ValueError("the pinned support is empty")
        work = Work() if work is None else work
        answer = self.pins.copy()
        residual = self.active.copy()
        for v in self.active:
            answer[v] = bit(v,residual,self.neighbors,rng,work)
            if not condition(v,answer[v],residual,self.pairs):
                raise ArithmeticError("positive-mass branch required")
        return answer


def thermal(N,q,floor,feasible,energy,ground,rng,work):
    """Use collision probability to avoid needing the number of ground spins.

    The ground callback must be uniform over the feasible minimum-energy spins.
    All calls consume fresh fair bits. Each feasible spin has equal naming multiplicity.
    """
    if not 0 < q <= F(1,1<<N):
        raise ValueError("invalid registered weight")
    a,b = q.numerator,q.denominator
    while True:
        if rng.randrange(b+(a<<N)) < b:
            return ground()
        work.hot_proposals += 1
        x = rng.getrandbits(N)
        if not feasible(x):
            continue
        delta = energy(x)-floor
        if delta < 0:
            raise ArithmeticError("declared ground energy is too high")
        if not delta or rng.randrange(b**(delta-1)) >= a**(delta-1):
            continue
        if ground() == ground():
            work.collisions += 1
            return x
