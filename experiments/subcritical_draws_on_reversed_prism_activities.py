"""Fresh subcritical calls for the normalized occupation of recovered prism sites."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from exact_draws_by_interval_refinement_on_mixed_prism_ports import thermal
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from mixed_private_gates_from_received_prism_observations import PrivateGateShore
from mixed_signed_prism_block_ratios import condition, prepare_tables
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference
from prism_shore_product_coins import vacant_product_root


CAP = F(3,4)


@dataclass
class Cost:
    calls: int = 0
    roots: int = 0
    products: int = 0
    scaled: int = 0
    rounds: int = 0
    hot_proposals: int = 0
    collisions: int = 0


def toss(prob,rng):
    if not 0 <= prob <= 1:
        raise ArithmeticError("invalid probability")
    return rng.randrange(prob.denominator)<prob.numerator


def tilt(v,active,incident,k):
    """Row 1 before edge k and row 0 after. The queried endpoint itself receives row 0."""
    env = active.copy()
    del env[v]
    for j,(u,(a,b,c,d)) in enumerate(incident):
        env[u] *= d/c if j<k else b/a
    return env


def coefficients(activity,table):
    """Write f(x)=p0 or p1, mixed by the normalized tilted occupation coin."""
    a,b,c,d = table
    tilted = activity*b/a
    p0 = c/a
    p1 = p0+(d/b-p0)*tilted/(1+tilted)
    if not 0 <= min(p0,p1) <= max(p0,p1) <= CAP or abs(p1-p0)>F(27,100):
        raise ArithmeticError("pair bound violated")
    return p0,p1


def _demand(v,active,pairs,rng,work):
    """Yield only those tilted child occupations needed for this particular fair tape."""
    work.calls += 1
    mu = active[v]
    if not mu:
        return False
    edges = [(u,t) for u,t in pairs[v].items() if u in active]
    if not edges:
        return True
    while True:
        work.products += 1
        if toss(CAP**len(edges),rng):
            for k,(u,table) in enumerate(edges):
                p0,p1 = coefficients(active[u],table)
                # A single random threshold branches only in the interval between p0 and p1.
                lo,hi = sorted((p0/CAP,p1/CAP))
                den = lo.denominator*hi.denominator
                z = rng.randrange(den)
                if z < lo*den:
                    continue
                if z >= hi*den:
                    break
                child = yield u,tilt(v,active,edges,k)
                if child != (p1>p0):
                    break
            else:
                return True
        if not toss(mu/(1+mu),rng):
            return False


def normalized(v,active,pairs,rng,work,request=_demand):
    """Occupation divided by mu/(1+mu), with an explicit stack for long chains."""
    pending = [request(v,active,pairs,rng,work)]
    value = None
    while pending:
        try:
            u,env = pending[-1].send(value)
        except StopIteration as reply:
            pending.pop()
            value = reply.value
        else:
            pending.append(request(u,env,pairs,rng,work))
            value = None
    return value


def primary_bit(v,active,pairs,rng,work,scale=F(1),request=_demand):
    mu = active[v]
    work.roots += 1
    return (toss(scale*mu/(1+mu),rng)
            and normalized(v,active,pairs,rng,work,request))


class BranchKernel:
    """The receiver supplies folded unaries and distinct, loop-free, oriented pairs."""
    limit = 2
    request = staticmethod(_demand)

    def __init__(self,weights,edges):
        edges=tuple(edges)
        if any(x<=0 or y<0 or y>self.limit*x for x,y in weights.values()):
            raise ValueError(f"recovered activity outside [0,{self.limit}]")
        if any(u==v for u,v,t in edges):
            raise ValueError("fold loops into the supplied unaries")
        self.scale,_,self.pairs=prepare_tables({v:(1,1) for v in weights},edges)
        self.scale *= prod(w[0] for w in weights.values())
        self.active={v:F(y,x) for v,(x,y) in weights.items()}

    def draw_exact(self,rng,work):
        active=self.active.copy()
        result={}
        for v in self.active:
            bit=int(primary_bit(v,active,self.pairs,rng,work,request=self.request))
            if not condition(v,bit,active,self.pairs):
                raise ArithmeticError("a forbidden branch was chosen")
            result[v]=bit
        return result

    def scaled_occupation(self,rng,work):
        """Return a callback for vacancies using independently sampled conditional histories."""
        environments=[]
        active=self.active.copy()
        for v in self.active:
            environments.append((v,active.copy()))
            condition(v,0,active,self.pairs)
        def sample(index):
            v,env=environments[index]
            work.scaled += 1
            return primary_bit(v,env,self.pairs,rng,work,F(self.limit+1,self.limit),self.request)
        return sample


def scalar_root(x,k,rng):
    """Unbiased x^(1/k) for rational x in [0,1]."""
    prefix,den=0,1
    while True:
        if x.denominator*(prefix+1)**k <= x.numerator*den**k:
            return True
        if x.denominator*prefix**k >= x.numerator*den**k:
            return False
        prefix=2*prefix+rng.randrange(2)
        den*=2


def simple_vacant_root(occupied_scaled,count,power,rng):
    """Reference product of separate roots. Expected at most three callbacks per site."""
    if power<count or power<1:
        raise ValueError("root power too small")
    for i in range(count):
        j=1
        while rng.randrange(3)<2 and occupied_scaled(i):
            if rng.randrange(power*j)==0:
                return False
            j+=1
    return True


def choose_shore(shores,rng,work,product_root):
    if len(shores)==1:
        return shores[0]
    if len(shores)!=2:
        raise ValueError("expected one or two old shores")
    constant=[s.scalar*s.kernel.scale for s in shores]
    norm=max(constant)
    sizes=[len(s.kernel.active) for s in shores]
    levels=(max(1,*sizes)-1).bit_length()
    power=1<<levels
    coins=[s.kernel.scaled_occupation(rng,work) for s in shores]

    def choose(level):
        if level:
            while True:
                j=choose(level-1)
                if choose(level-1)==j:
                    return j
        while True:
            work.rounds+=1
            i=rng.randrange(2)
            if (scalar_root(F(constant[i],norm),power,rng)
                    and product_root(coins[1-i],sizes[1-i],power,rng)):
                return i
    return shores[choose(levels)]


class BranchShore:
    def __init__(self,law,old,logical):
        PrivateGateShore.__init__(self,law,old,logical,kernel_type=BranchKernel)

    restore=PrivateGateShore.restore
    draw_exact=PrivateGateShore.draw_exact


class BranchReference(ReceivedMatchingReference):
    shore_type=BranchShore

    def logical_draw(self,rng,*,work=None,product_root=vacant_product_root):
        if work is None:
            work=Cost()
        def ground():
            return choose_shore(self.shores,rng,work,product_root).draw_exact(rng,work)
        def feasible(x):
            return all((x&mask).bit_count()%2==rhs for _,mask,rhs in self.fiber.logical)
        return thermal(self.law.N,self.law.q,self.law.floor,feasible,
                       self.law.energy,ground,rng,work)


def draw_branch_word(printed,pins,observations,rng,*,weight=None,**options):
    reader=NumberedCyclicSAT(printed)
    model=BranchReference(reader,pins,observations,weight=weight)
    return reader.native.complete(model.draw(rng,**options))
