"""Complement the full stars and regularize at the exact binomial minimum's Chernoff price."""

from collections import defaultdict,deque
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift,parameters_at_rate


DEGREE = 3_571_320
SAME_SCOPE_DEGREE = 6_614_624
TILT = F(997281691587,10**12)
COST_TILT = F(994972537353826466283963,10**24)
COUNT_TILT = F(1001150902242120987965758,10**24)
BASE_ERROR = F(1,2**48)
REPAIR = F(1,2**48)
PRE_JOIN_FRACTION = F(3,32)+F(1,10**12)


@lru_cache(None)
def fair_loss_mass(n):
    bank = [F(comb(n,i)*3**(n-i),4**n) for i in range(n+1)]
    return tuple(sum(x*y for i,x in enumerate(bank) for j,y in enumerate(bank) if min(i,j)==h)
                 for h in range(n+1))


@lru_cache(None)
def log_bounds(x,terms=28):
    """Outward rational bounds on log(x) from the odd atanh series."""
    if x<=0:
        raise ValueError("logarithm requires a positive argument")
    if x<1:
        low,high = log_bounds(1/x,terms)
        return -high,-low
    t = (x-1)/(x+1)
    partial = 2*sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    error = 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return partial,partial+error


@lru_cache(None)
def rate_bounds(degree,goal,tilt,base_error=F(0)):
    """Upper TV error in the whole-word mean, with the entropy of every clone word charged."""
    mass = fair_loss_mass(15)
    m = sum(b*tilt**i for i,b in enumerate(mass))
    m += base_error*(1-tilt**15)
    lz,uz = log_bounds(tilt)
    lm,um = log_bounds(m)
    l2,u2 = log_bounds(F(2))
    return 30*goal*lz-um-60*u2/degree,30*goal*uz-lm-60*l2/degree


@lru_cache(None)
def joint_terms(cost_tilt,count_tilt):
    """Weight, optimized loss and conditional centered false count for the two banks."""
    z,u = cost_tilt,count_tilt
    one_false = 2*u/(1+2*u)
    terms = []
    for left in range(16):
        for right in range(16):
            both = left+right
            loss = min(left,right)
            choices = comb(15,left)*comb(15,right)
            weight = choices*z**loss*u**(2*both-30)*(1+2*u)**(30-both)/4**30
            terms.append((weight,loss,2*both+(30-both)*one_false-30))
    return tuple(terms)


@lru_cache(None)
def conditioned_rate(degree,goal,z=COST_TILT,u=COUNT_TILT,base_error=BASE_ERROR):
    terms = joint_terms(z,u)
    pgf = sum(weight for weight,_,_ in terms)
    # For 0<z<=1 and u>=1 the score lies between 0 and u**30.
    if not 0<z<=1 or u<1:
        raise ValueError("expected a lower loss tilt and a nonnegative count tilt")
    low,high = log_bounds(pgf+base_error*u**30)
    lz,uz = log_bounds(z)
    l2,u2 = log_bounds(F(2))
    return 30*goal*lz-high-60*u2/degree,30*goal*uz-low-60*l2/degree


def connect_and_complement(stars,connector_weight,complete_connectors=False):
    """Preserve each old star's weight and attach tree connectors with a private bit in each row."""
    stars = tuple(tuple(s) for s in stars)
    if not stars or any(len(s)!=60 or 0 in s or len(set(map(abs,s)))!=60 for s in stars):
        raise ValueError("expected sixty distinct exterior positions at each pivot")
    if not isinstance(connector_weight,int) or connector_weight<1:
        raise ValueError("need a positive integer replication")
    sites = {abs(v) for s in stars for v in s}
    neighbors = defaultdict(list)
    for i,star in enumerate(stars):
        for v in star:
            neighbors[abs(v)].append(~i)
            neighbors[~i].append(abs(v))
    roots = []
    seen = set()
    for v in sorted(sites):
        if v in seen:
            continue
        roots.append(v)
        seen.add(v)
        todo = deque([v])
        while todo:
            x = todo.popleft()
            for y in neighbors[x]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    # Replicating the one connected component would only change the global multiplicity.
    multiplicity = connector_weight if len(roots)>1 else 1
    base = [s for s in stars for _ in range(multiplicity)]
    last = max(sites)
    for a,b in zip(roots,roots[1:]):
        if complete_connectors:
            left = [a,*range(last+1,last+31)]
            right = [b,*range(last+31,last+61)]
            for omitted in left:
                active = [v for v in left if v!=omitted]
                active = [(-v if j%2 else v) for j,v in enumerate(active)]
                for skipped in right:
                    base.append(tuple(active+[v for v in right if v!=skipped]))
        else:
            row = list(range(last+1,last+61))
            row[0],row[2] = a,b
            base.append(tuple(row))
        last += 60
    return tuple(signed for s in base for signed in (s,tuple(-v for v in s)))


def balanced_fallback(degree):
    """A connected all-odd zero word; every pivot and every exterior site has balanced signs."""
    if degree<2 or degree%2:
        raise ValueError("need a positive even degree")
    n = 30*((degree+29)//30)
    for offset in range(degree):
        for head in range(n):
            a = 1+(head-offset)%n
            b = n+1+head
            p = 2*n+1+(offset*n+head)//30
            neg_a = offset%2
            neg_b = (head+offset)%2
            neg_p = 1^neg_a^neg_b
            yield (-p if neg_p else p,-a if neg_a else a,-b if neg_b else b)


def regularized_rows(stars,rng=None):
    """Given the published whole-word source at TV <= BASE_ERROR/2, return ordinary signed rows."""
    price = conditioned_rate(DEGREE,PRE_JOIN_FRACTION)[0]
    base = connect_and_complement(stars,2*BASE_ERROR.denominator)
    groups = len({v for s in base for v in s})
    copies,length,budget = parameters_at_rate(len(base),DEGREE,REPAIR,price,True,groups)
    try:
        lift = SocketLift(base,copies,DEGREE,rng=rng,by_sign=True)
    except TimeoutError:
        return balanced_fallback(DEGREE)
    if lift.remove_short_cycles(length,budget) is None:
        return balanced_fallback(DEGREE)
    lift.join_components()
    return iter(ordinary_rows(tuple(lift.materialize())))
