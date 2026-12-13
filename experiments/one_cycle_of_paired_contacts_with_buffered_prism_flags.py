"""One paired cycle with external singleton requests and exact four-site transfers."""
from fractions import Fraction as F
from itertools import product

from one_fixed_singleton_per_triangle_in_the_measured_prism import vacancy_probe
from permuted_singletons_on_cycles_of_paired_prism_contacts import CycleContacts, Split, bitset
from satisfying_paths_in_triangles_of_paired_prism_contacts import PathFormula,Route


def ring(sigma):
    return CycleContacts([((i-1)%len(sigma),i) for i in range(len(sigma))],sigma)


def transposition(p):
    if p<3:
        raise ValueError("need at least seven positions")
    n = 2*p+1
    targets = [(i+2)%n for i in range(n)]
    targets[0],targets[-3] = targets[-3],targets[0]
    return ring(targets)


def probe(h,inverted=False):
    """The first tied flag pairs directly, or its default singleton is negated."""
    rows = list(vacancy_probe(h).rows)
    a,b,c = rows[0]
    rows[0] = (a,c,b)
    return Split(rows,inverted=inverted,by_color=True)


def block(left):
    """The four flags own all preceding targets, including the incoming seam."""
    for x in product(range(2),repeat=4):
        y = tuple(a+b for a,b in zip((left,)+x,x))
        if max(y)<=1 and all(x[i]<=y[j] for i,j in enumerate((3,0,1,2))):
            yield x


def chain(k):
    if k<1:
        raise ValueError("positive segment length required")
    q = 1<<k
    return ((q,0),(2*q-2,1))


def unrank(left,last,k,index):
    """Sample by rank with the terminal fixed. The last contact beyond it is external."""
    if not 0<=index<chain(k)[left][last]:
        raise IndexError("segment rank")
    for j in reversed(range(k)):
        for x in block(left):
            mass = chain(j)[x[-1]][last] if j else int(x[-1]==last)
            if index<mass:
                yield from x
                left = x[-1]
                break
            index -= mass
        else:
            raise ArithmeticError("lost segment mass")
    assert left==last and not index


class Buffered:
    """Put two oppositely directed chains between consecutive real groups.

    A center supplies one of the leftover real targets. Every interface between
    a chain and a real flag remains available for a real request or a center.
    """
    def __init__(self,route,k,*,reverse=False):
        self.route = route
        self.k = k
        self.matrix = chain(k)
        self.real = {}
        self.groups = [(i,) for i in range(len(route.next)) if i not in route.paired]
        self.groups.extend(route.conflicts)
        self.centers = {}
        self.tip = set()
        n = 0
        gaps = []
        dest = {}
        for group in self.groups:
            for i in group:
                self.real[i] = n
                n += 1
            c = n+4*k
            gaps.append(c)
            for d in [-1,1]:
                for j in range(k):
                    start = c+4*d*j
                    for a,b in enumerate((3,0,1,2)):
                        dest[start+(a+1)*d] = max(start+b*d,start+(b+1)*d)
                self.tip.add(c+d*4*k)
            n += 1+8*k
        for i in dest:
            dest[i] %= n
        available = set(range(n))-set(dest.values())
        live = set(self.real.values())
        by_target = {}
        for j in sorted(available):
            ports = frozenset({j,(j-1)%n}&live)
            if not ports:
                raise ValueError("a request slot has no real endpoint")
            by_target.setdefault(ports,[]).append(j)
        self.required = {}
        for i,row in enumerate(route.next):
            allowed = by_target.get(frozenset(self.real[a] for a in row))
            if not allowed:
                raise ValueError("real target unavailable")
            dest[self.real[i]] = self.required[i] = allowed.pop()
        free = sorted(available-set(self.required.values()),reverse=reverse)
        assert len(free)==len(gaps)
        self.centers = dict(zip(gaps,free,strict=True))
        dest.update(self.centers)
        self.contacts = ring(tuple(dest[i] for i in range(n)))
        assert self.real[0]==0 and len(self.tip)==2*len(gaps)

    @property
    def clean_base(self):
        return 1<<(2*len(self.groups)*self.k)

    @property
    def factor(self):
        q = 1<<self.k
        return F(q*q+(2*q-2)**2,q*q)

    def bound(self):
        # Relative to the clean default count. No independence of tip events.
        return F(1<<(len(self.real)+5*len(self.groups)),1<<self.k)

    def options(self,chosen):
        if not self.route.accepts(chosen):
            raise ValueError("invalid real path")
        active = {self.real[i] for i in chosen}
        free = {c for c,j in self.centers.items()
                if not active.isdisjoint(self.contacts.pairs[j])}
        return active,free

    def clean_count(self,chosen):
        _,free = self.options(chosen)
        w = self.clean_base*self.factor**len(free)
        assert w.denominator==1
        return w.numerator

    def clean_selection(self,chosen,rank):
        active,free = self.options(chosen)
        for c in self.centers:
            width = self.matrix[0][0]**2
            group = width + (self.matrix[1][0]**2 if c in free else 0)
            rank,digit = divmod(rank,group)
            on = int(digit>=width)
            digit -= on*width
            if on:
                active.add(c)
            for d in (-1,1):
                digit,i = divmod(digit,self.matrix[on][0])
                for a,b in enumerate(unrank(on,0,self.k,i),1):
                    if b:
                        active.add(c+d*a)
            assert not digit
        if rank:
            raise IndexError("outside clean count")
        assert active.isdisjoint(self.tip)
        return self.contacts.selection(active)

    def summary(self,nvars,clauses,padding):
        """The real first-true paths, independent of thermal and leaking mass."""
        g = len(self.groups)
        power = padding+2*nvars+15*clauses
        assert g==padding+3*nvars+29*clauses
        return self.clean_base,self.factor**power,self.bound()


def toy(k=1):
    # Singleton a -> (b,c). Then b,c each request a different unary target of a.
    net = Route()
    a = net.flag()
    b,c = net.exclude(net.flag(),net.flag())
    net.step(a,b,c)
    net.step(b,a)
    net.step(c,a)
    return Buffered(net,k,reverse=True)


def compiled(n,clauses,padding=1,slack=5):
    p = PathFormula(n,clauses,padding)
    tags = len(p.route.next)
    groups = tags-len(p.route.conflicts)
    return p,Buffered(p.route,tags+5*groups+slack)
