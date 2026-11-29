"""Exact finite Gaussian-wave price for signed comparisons across all thirty pivot rows."""

from collections import defaultdict,deque
from fractions import Fraction as F
from functools import lru_cache
from math import comb,isqrt,prod

from deterministic_local_hyperplanes_on_signed_clauses import _color_clause_supports
from exterior_pair_waves_before_pivot_repair import ExteriorPairWave,role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def bank_coefficients(n,touched):
    """Count the two endpoint spins on every row with their selected Walsh signs."""
    coefficients = [1]
    for i in range(n):
        constant = -1 if i<touched else 3
        coefficients = [constant*a+b for a,b in zip(coefficients+[0],[0]+coefficients)]
    return coefficients


@lru_cache(None)
def walsh(n,left,right,power=1):
    a,b = bank_coefficients(n,left),bank_coefficients(n,right)
    return F(sum(min(i,j)**power*x*y for i,x in enumerate(a) for j,y in enumerate(b)),1 << (4*n))


def patterns(n,count):
    """One representative per orbit under row and mate permutations within a bank."""
    for doubles in range(count//2+1):
        singles = count-2*doubles
        if doubles+singles<=n:
            positions = tuple(range(2*doubles))+tuple(2*j for j in range(doubles,doubles+singles))
            yield positions,doubles+singles,comb(n,doubles)*comb(n-doubles,singles)*(1 << singles)


def pair_type(i,j,n):
    if i//2==j//2:
        return 0
    return 1 if (i<2*n)==(j<2*n) else 2


def gaussian_terms(n,cov):
    """First two nonconstant terms of the normal density, prior to the factors 2/pi."""
    def edge(i,j):
        return cov[pair_type(i,j,n)]
    terms = []
    for size in (2,4):
        total = 0
        for l in range(size+1):
            for x,a,nx in patterns(n,l):
                for y,b,ny in patterns(n,size-l):
                    t = x+tuple(2*n+i for i in y)
                    if size==2:
                        contraction = edge(*t)
                    else:
                        i,j,k,h = t
                        contraction = edge(i,j)*edge(k,h)+edge(i,k)*edge(j,h)+edge(i,h)*edge(j,k)
                    total += nx*ny*walsh(n,a,b)*contraction
        terms.append(total)
    return terms


def matrix_parameters(n,mate):
    """B=ss^T-I-(mate+1)M on 4n positions. Store mate, same bank, opposite bank."""
    m = 4*n
    c = mate+1
    w = mate*mate+m-2
    B = (-mate,1,-1)
    shared = m-2-2*c
    B2 = (2*c+shared,shared,-shared)
    eigen = [(m-1-c,1),(-1-c,2*n-1),(c-1,2*n)]
    return w,B,B2,eigen


def profile(n,mate,degree,radius):
    """Fixed rational profile. For the listed degrees the shell scale has an integer root."""
    w,B,B2,eigen = matrix_parameters(n,mate)
    kappa = (degree-1)*w
    root = isqrt(kappa)
    if degree<2 or radius<1 or root*root!=kappa:
        raise ValueError("need a positive radius and square shell scale")
    c = [(j+1)*(radius+1-j) for j in range(radius+1)]
    a0 = sum(x*x for x in c)
    a1 = F(sum(x*y for x,y in zip(c,c[1:])),root)
    a2 = F(sum(x*x for x in c[1:]),kappa)
    scale = a0+w*a2
    # Eigenvalues of the covariance perturbation, and its three off-diagonal entries.
    modes = [((2*a1*t+a2*(t*t-w))/scale,mult) for t,mult in eigen]
    cov = tuple((2*a1*b+a2*bb)/scale for b,bb in zip(B,B2))
    return cov,modes


def sqrt_bounds(x,places=50):
    if x<0:
        raise ArithmeticError("negative squared norm")
    scale = 10**places
    root = isqrt(x.numerator*scale**2//x.denominator)
    return F(root,scale), F(root+1,scale)


def finite_price(n,mate,degree,radius):
    cov,modes = profile(n,mate,degree,radius)
    return price_from_covariance(n,cov,modes)


def price_from_covariance(n,cov,modes):
    if any(abs(x)>=1 for x,_ in modes):
        raise ValueError("the L2 density calculation requires perturbation norm below one")
    trace2 = sum(k*x*x for x,k in modes)
    trace4 = sum(k*x**4 for x,k in modes)
    determinant = prod((1-x*x)**k for x,k in modes)
    _,second_moment_upper = sqrt_bounds(1/determinant)
    tail = second_moment_upper-1-trace2/2-trace2**2/8-trace4/4
    base = walsh(n,0,0)
    variance = walsh(n,0,0,2)-base**2
    _,remainder = sqrt_bounds(variance*tail)
    first,second = gaussian_terms(n,cov)
    # The two classical rational enclosures 333/106 < pi < 355/113.
    lo,hi = F(226,355),F(212,333)
    upper = base+max(lo*first,hi*first)+max(lo*lo*second,hi*hi*second)+remainder
    lower = base+min(lo*first,hi*first)+min(lo*lo*second,hi*hi*second)-remainder
    return lower/(2*n),upper/(2*n),remainder/(2*n)


@lru_cache(None)
def second_order_matrix():
    unit = [[int(i==j) for j in range(3)] for i in range(3)]
    def q(x):
        return gaussian_terms(15,x)[1]/30
    return [[(q([a+b for a,b in zip(x,y)])-q(x)-q(y))/2 for y in unit] for x in unit]


def symmetric_rule_floor(degree):
    """Universal price lower bound for centered local Gaussian fields with the three common covariances."""
    counts = (1,28,30)
    coefficients = tuple(walsh(15,a,b) for a,b in ((1,0),(2,0),(1,1)))
    w = sum(k*h*h for k,h in zip(counts,coefficients))
    a,b,c = coefficients
    sibling_lower = min(a+28*b+30*c,a+28*b-30*c,a-2*b,-a)
    variance = walsh(15,0,0,2)-walsh(15,0,0)**2
    # Orient the factor tree. The weighted parent-to-child shift has norm sqrt((D-1)w).
    first = (2*sqrt_bounds((degree-1)*w)[1]-sibling_lower)/degree
    # Taking the covariance itself as test weights bounds all three directions together.
    rho_norm = (2*sqrt_bounds(F(degree-1))[1]+sqrt_bounds(F(59))[1])/degree
    squared = 60*rho_norm**2
    if squared>F(1,4):
        raise ValueError("the small covariance trace bound is insufficient")
    # The second-order matrix is positive definite. Check the three leading minors.
    u,v,w = second_order_matrix()[0]
    _,x,y = second_order_matrix()[1]
    z = second_order_matrix()[2][2]
    if min(u,u*x-v*v,u*(x*z-y*y)-v*(v*z-w*y)+w*(v*y-w*x))<=0:
        raise ArithmeticError("the sign of the fourth-degree contribution is uncertified")
    remainder = sqrt_bounds(variance*5*squared**3/(16*(1-squared)))[1]
    return walsh(15,0,0)/30-F(212,333)*first-remainder/30


@lru_cache(None)
def calibration(actual):
    for j in (1,2,4,8,16,24,32,48,64,72,80,84,86,88,90,91,92):
        degree = 1+158*j*j
        if degree>=actual:
            for radius in (1,2,4,8,16,32,64):
                if finite_price(15,10,degree,radius)[1]<F(3,32):
                    return degree,radius
    raise ValueError("exterior occurrence is outside the certified degree range")


@lru_cache(None)
def square_weights(value):
    """A shared list of integer normal coefficients having the required total variance."""
    weights = []
    unit = 1
    while value:
        value,multiplicity = divmod(value,4)
        weights.extend([unit]*multiplicity)
        unit *= 2
    return tuple(weights)


def tree_ball(neighbors,root,radius):
    """Check that the induced bipartite ball has no collision between reduced paths."""
    seen = {root}
    pending = deque([(root,None,0)])
    while pending:
        u,parent,distance = pending.popleft()
        if distance==radius:
            continue
        for v in neighbors[u]:
            if v==parent:
                continue
            if v in seen:
                return False
            seen.add(v)
            pending.append((v,u,distance+1))
    return True


class CrossRowWave(ExteriorPairWave):
    """Build integer linear forms on the actual neighborhoods, with shared missing branches."""

    def __init__(self,rows,designation=None,*,degree=None,radius=None):
        self.groups = role_rows(rows,designation)
        self.rows = [row for group in self.groups.values() for row in group]
        self.slots = {}
        neighbors = defaultdict(list)
        positions = defaultdict(list)
        for f,group in self.groups.items():
            ordered = sorted(group,key=lambda row: row[0]<0)
            slots = tuple(v for row in ordered for v in row[1:])
            self.slots[f] = slots
            for i,lit in enumerate(slots):
                v = abs(lit)
                neighbors[-f].append(v)
                neighbors[v].append(-f)
                positions[v].append((f,i))
        actual = max(map(len,positions.values()))
        if degree is None and radius is None:
            degree,radius = calibration(actual)
        if degree is None or radius is None or degree<max(2,actual):
            raise ValueError("supply both a valid degree cap and its radius")
        if finite_price(15,10,degree,radius)[1]>=F(3,32):
            raise ValueError("this Gaussian profile has no certified strict mean")
        if any(not tree_ball(neighbors,-f,2*radius+1) for f in self.slots):
            raise ValueError("the pivot neighborhood contains a short cycle")
        self.degree,self.radius = degree,radius
        w,B,_,_ = matrix_parameters(15,10)
        root = isqrt((degree-1)*w)
        shape = [(j+1)*(radius+1-j) for j in range(radius+1)]
        shell = [shape[j]*root**(radius-j) for j in range(radius+1)]
        self.labels = {}
        for start in positions:
            form = {}
            pending = deque([(start,None,0,1)])
            while pending:
                v,parent,t,product = pending.popleft()
                form[v,0,0] = product*shell[t]
                if t==radius:
                    continue
                weights = square_weights(w*(degree-len(positions[v])))
                unit = product*root**(radius-t-1)
                for h in range(1,radius-t+1):
                    for j,weight in enumerate(weights):
                        form[v,h,j] = unit*shape[t+h]*weight
                for f,i in positions[v]:
                    if f==parent:
                        continue
                    slots = self.slots[f]
                    for j,lit in enumerate(slots):
                        if i!=j:
                            sign = 1 if (slots[i]<0)==(lit<0) else -1
                            step = sign*B[pair_type(i,j,15)]
                            pending.append((abs(lit),f,t+1,product*step))
            self.labels[start] = form
        self.colors = _color_clause_supports(self.slots.values(),self.labels)
        self.color_count = max(self.colors.values())+1
        self.forms = {v:{self.colors[key]:a for key,a in row.items()} for v,row in self.labels.items()}


def passing_printed(printed,designated_names=None):
    """Read the received names, find an old word and check its complete microscopic lift."""
    printed = tuple(tuple(r) for r in printed)
    source,decorated,mapping = recover_printed_junctions(printed)
    designation = None
    if designated_names is not None:
        names = set(map(abs,designated_names))
        designation = {v for v,image in mapping.items() if abs(image) in names}
        if len(designation)!=len(names):
            raise ValueError("some supplied pivot names could not be recovered")
    model = CrossRowWave(source,designation)
    word = model.passing_word()
    if word is None:
        raise ArithmeticError("no strict direction at a certified mean")
    cost = loss(source,word)
    return _physical_word(printed,source,decorated,mapping,word,cost),cost


if __name__=="__main__":
    print("Walsh numerators over 2^60",[int(walsh(15,a,b)*2**60) for a,b in ((1,0),(2,0),(1,1))])
    for k,j in ((11,85),(11,86),(10,92),(10,93)):
        d = 1+(k*k+58)*j*j
        for r in (8,16,32,64,128):
            l,u,e = finite_price(15,k,d,r)
            print(k,d,r,"normalized excess and tail at scale 10^12",*[int(x*10**12) for x in (l-F(3,32),u-F(3,32),e)])
