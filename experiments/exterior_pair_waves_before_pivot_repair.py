"""Round signed exterior pairs, certify their joint Gaussian law, and optimize the pivots."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, lcm

from deterministic_local_hyperplanes_on_signed_clauses import ColoredShellForms, _color_clause_supports
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def critical_correlation():
    """Outward rational bounds proved by the accompanying binomial and sine checks."""
    lower = F(2119544235067472, 10**18)
    return lower, lower + F(1, 10**18)


def odd_scale(degree):
    """Dyadic approximation from below to the inverse square root of the branch count."""
    denominator=1<<48
    return F(isqrt(denominator**2//(degree-1)),denominator)


def radial_certificate(degree,radius):
    """Positive magnitude of the transported edge correlation, exactly rational."""
    if degree<2 or radius<1:
        raise ValueError("degree at least two and positive radius required")
    if radius==1:
        root=F(isqrt(degree<<96),1<<48)
        return 2*root/(root*root+degree)
    if radius%2:
        raise ValueError("the symmetric parabolic price here uses an even radius")
    b=degree-1
    t=odd_scale(degree)
    shape=1-F(5,(radius+1)**2+1)
    return 4*b*t*shape/(degree*(1+b*t*t))


def chosen_radius(degree):
    if degree<2:
        raise ValueError("use degree at least two for regular padding")
    threshold=critical_correlation()[1]
    for radius in (1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192):
        if radial_certificate(degree,radius)>threshold:
            return radius
    return None


def integer_shell(degree,radius):
    if radius==1:
        values=[F(isqrt(degree<<96),1<<48),F(1)]
    else:
        b=degree-1
        t=odd_scale(degree)
        values=[F(0)]+[F(j*(radius+1-j),b**(j//2))*(t if j%2 else 1)
                         for j in range(1,radius+1)]
    scale=lcm(*(v.denominator for v in values))
    shell=[int(v*scale) for v in values]
    factor=gcd(*shell)
    return [v//factor for v in shell]


@cache
def ghost_weights(degree,deficit,depth):
    """A base-four sum of squares for the number of dummy sites in a private sphere."""
    b=degree-1
    left=deficit*(b if depth%2==0 else 1)
    unit=b**((depth-1)//2)
    result=[]
    while left:
        left,digit=divmod(left,4)
        result.extend([unit]*digit)
        unit*=2
    return tuple(result)


def discover_pivots(rows):
    """Solve forced singleton and two-candidate pivot clauses using affine equations."""
    counts=Counter(v for row in rows for v in row)
    eligible={abs(v) for v in counts if counts[v]==counts[-v]==15}
    fixed=0
    edges=defaultdict(list)
    for row in rows:
        options=[abs(v) for v in row if abs(v) in eligible]
        if len(options)==1:
            a,b=options[0],fixed
        elif len(options)==2:
            a,b=options
        else:
            return None
        edges[a].append(b)
        edges[b].append(a)
    values={}
    for root in (fixed,*sorted(eligible)):
        if root in values:
            continue
        values[root]=0
        queue=deque([root])
        while queue:
            u=queue.popleft()
            for v in edges[u]:
                preferred=1-values[u]
                if v in values:
                    if values[v]!=preferred:
                        return None
                else:
                    values[v]=preferred
                    queue.append(v)
    return {v for v in eligible if values[v]}


def role_rows(rows,designation=None):
    raw=tuple(tuple(row) for row in rows)
    if not raw or any(len(r) != 3 or any(type(v) is not int or v == 0 for v in r)
                      or len(set(map(abs,r))) != 3 for r in raw):
        raise ValueError("expected nonempty proper signed ternary clauses")
    pivots=discover_pivots(raw) if designation is None else set(designation)
    if not pivots:
        raise ValueError("pivot shore could not be read from the clauses")
    grouped=defaultdict(list)
    for row in raw:
        owner=[v for v in row if abs(v) in pivots]
        if len(owner)!=1:
            raise ValueError("every row must have exactly one designated pivot")
        pivot=owner[0]
        grouped[abs(pivot)].append((pivot,*(v for v in row if v!=pivot)))
    if set(grouped)!=pivots:
        raise ValueError("unused designated pivot")
    for v,group in grouped.items():
        if len(group)!=30 or sum(p==v for p,_,_ in group)!=15:
            raise ValueError("expected 15 occurrences of each pivot sign")
        if len({abs(x) for row in group for x in row[1:]})!=60:
            raise ValueError("exterior sites must be distinct within each star")
    return grouped


def inner(left,right):
    if len(left)>len(right):
        left,right=right,left
    return sum(a*right.get(label,0) for label,a in left.items())


class ExteriorPairWave(ColoredShellForms):
    """Use the existing integer-chamber search after changing the field and its verified cost."""

    def __init__(self, rows, designation=None, *, degree=None, radius=None):
        self.groups=role_rows(rows,designation)
        self.rows=[row for group in self.groups.values() for row in group]
        neighbors=defaultdict(dict)
        for _,a,b in self.rows:
            u,v=abs(a),abs(b)
            if v in neighbors[u]:
                raise ValueError("a repeated exterior edge invalidates the simple graph rule")
            transport=1 if (a<0)!=(b<0) else -1
            neighbors[u][v]=neighbors[v][u]=transport
        actual=max(map(len,neighbors.values()))
        self.degree=max(2,actual) if degree is None else degree
        if self.degree<max(2,actual):
            raise ValueError("exterior degree exceeds the regular cap")
        self.radius=chosen_radius(self.degree) if radius is None else radius
        if self.radius is None or radial_certificate(self.degree,self.radius)<=critical_correlation()[1]:
            raise ValueError("the radial price does not certify a strict pass")
        self.shell=integer_shell(self.degree,self.radius)
        deficits={v:self.degree-len(ng) for v,ng in neighbors.items()}
        self.labels={}
        for root in neighbors:
            labels={}
            seen={root}
            queue=deque([(root,0,1)])
            while queue:
                v,j,sign=queue.popleft()
                if self.shell[j]:
                    labels[v,0,0]=sign*self.shell[j]
                if deficits[v]:
                    for h in range(1,self.radius-j+1):
                        coefficient=sign*self.shell[j+h]
                        if coefficient:
                            for t,weight in enumerate(ghost_weights(self.degree,deficits[v],h)):
                                labels[v,h,t]=coefficient*weight
                if j<self.radius:
                    for w,transport in neighbors[v].items():
                        if w not in seen:
                            seen.add(w)
                            queue.append((w,j+1,sign*transport))
            self.labels[root]=labels
        self._verify_stars()
        supports=[tuple(v for row in group for v in row[1:]) for group in self.groups.values()]
        self.colors=_color_clause_supports(supports,self.labels)
        self.color_count=max(self.colors.values())+1
        self.forms={v:{self.colors[key]:value for key,value in labels.items()}
                    for v,labels in self.labels.items()}

    def _verify_stars(self):
        target=radial_certificate(self.degree,self.radius)
        norms={v:inner(form,form) for v,form in self.labels.items()}
        if min(norms.values())<=0:
            raise ValueError("zero exterior site form")
        for group in self.groups.values():
            used=set()
            prior=[]
            for _,a,b in group:
                u,v=abs(a),abs(b)
                left,right=self.labels[u],self.labels[v]
                dot=inner(left,right)*(1 if (a<0)==(b<0) else -1)
                if dot>=0 or dot*dot<target**2*norms[u]*norms[v]:
                    raise ValueError("edge correlation fails the price certificate")
                labels=left.keys()|right.keys()
                if not used.isdisjoint(labels):
                    if any(inner(old,new) for old in prior for new in (left,right)):
                        raise ValueError("two critical pairs of one pivot are dependent")
                used.update(labels)
                prior.extend((left,right))

    def _check_direction(self,direction):
        primary={v:int(sum(a*direction[j] for j,a in row.items())<0)
                 for v,row in self.forms.items()}
        for raw in (primary,{v:1-b for v,b in primary.items()}):
            full=optimal_word(self.rows,raw)
            if 32*loss(self.rows,full)<3*len(self.rows):
                return full
        return None


def passing_printed(printed, designated_names=None):
    """Recover the received source names and return a completely scored microscopic word."""
    printed=tuple(tuple(r) for r in printed)
    source,decorated,mapping=recover_printed_junctions(printed)
    designation=None
    if designated_names is not None:
        supplied=set(map(abs,designated_names))
        designation={v for v,image in mapping.items() if abs(image) in supplied}
        if len(designation)!=len(supplied):
            raise ValueError("some supplied pivot names were not recovered")
    model=ExteriorPairWave(source,designation)
    word=model.passing_word()
    if word is None:
        raise ArithmeticError("strict mean had no passing chamber")
    score=loss(source,word)
    return _physical_word(printed,source,decorated,mapping,word,score),score
