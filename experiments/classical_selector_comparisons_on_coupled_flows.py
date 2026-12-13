"""Run the existing cographic and quadratic readers after private-table recovery."""

from functools import cached_property
from itertools import product

from cographic_local_normals import solve as cographic
from coupled_flows_from_the_numbered_prism_marker import require
from frobenius_fiber_contrasts import project
from linear_couplings_of_hidden_quadratic_sat_factors import Couplings
from quadratic_root_rank_for_closed_additions import QuadraticFiber
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import exact_pair
from semilinear_shift_grouping import independent,linear,solver


class SelectorSystem:
    """Parameterize the affine part once. Every coordinate here is input-derived."""
    def __init__(self,reader):
        self.reader = reader
        self.names = reader.public
        checks = reader.rows
        rhs = sum(b<<i for i,(_,b) in enumerate(checks))
        cols = [sum((row>>(x-1)&1)<<i for i,(row,_) in enumerate(checks))
                for x in self.names]
        inverse,self.kernel = solver(cols)
        self.origin = inverse(rhs)
        require(self.origin is not None,"infeasible affine system")
        self.dimension = len(self.kernel)
        self.pos = {x:i for i,x in enumerate(self.names)}
        self.gates = tuple(tuple((self.pos[abs(x)],int(x>0)) for x in c)
                           for c in reader.binary)
        require(all(len(c)==2 for c in self.gates),"expected a binary residual")
        forms = [sum((v>>i&1)<<j for j,v in enumerate(self.kernel))
                 for i in range(len(self.names))]
        self.planes = tuple((forms[a],forms[b],forms[a]^forms[b])
                            for ((a,_),(b,_)) in self.gates)

    def selectors(self,z):
        w = self.origin^linear(self.kernel,z)
        return {x:w>>i&1 for i,x in enumerate(self.names)}

    def failure(self,z):
        w = self.origin^linear(self.kernel,z)
        return sum((((w>>a)^s)&((w>>b)^t)&1)<<i
                   for i,((a,s),(b,t)) in enumerate(self.gates))

    @cached_property
    def core(self):
        return QuadraticFiber(self.dimension,len(self.gates),lambda x:(0,self.failure(x)))

    @cached_property
    def network(self):
        c = self.core
        require(not c.empty and c.rank,"need a surviving quadratic equation")
        return Couplings(len(c.basis),c.rank,
                         lambda y:project(c.masks,self.failure(c.origin^linear(c.basis,y))))

    @cached_property
    def count(self):
        c = self.core
        if c.empty:
            return 0
        reduced = self.network.count() if c.rank else (1<<len(c.basis))
        return reduced << c.free_radical_bits

    def unrank(self,index):
        """Undo the radical steps exactly as in FactoredJoin._restore."""
        require(0<=index<self.count,"bad selector index")
        c = self.core
        index,r = divmod(index,1<<c.free_radical_bits)
        y = self.network.unrank_bits(index) if c.rank else index
        z = c.origin^linear(c.basis,y)
        for masks,directions,inverse,free in reversed(c.radical_steps):
            r,j = divmod(r,1<<len(free))
            z ^= linear(directions,inverse(project(masks,self.failure(z)))^linear(free,j))
        require(not r and not self.failure(z),"bad restored register word")
        return self.selectors(z)

    def density(self):
        """Count distinct nonzero normal directions and give a necessary cographic cap."""
        normals = set(x for plane in self.planes for x in plane if x)
        r = len(independent(normals))
        return len(normals),r,max(r,3*r-3)

    def one_bond(self):
        """All prefixes in a representation of a single genuine rank-two gate."""
        require(len(self.planes)==1 and 0 not in self.planes[0],"not one bond")
        x,y,_ = self.planes[0]
        d = self.dimension
        # Preserve x,y themselves as the first two basis vectors.
        basis = [x,y]
        for i in range(d):
            if len(independent(basis+[1<<i]))>len(basis):
                basis.append(1<<i)
        pull = solver([sum((v>>i&1)<<j for j,v in enumerate(basis)) for i in range(d)])[0]
        (a,s),(b,t) = self.gates[0]
        # A positive literal fails at zero, a negative one at one.
        p,q = (self.origin>>a^s^1)&1,(self.origin>>b^t^1)&1
        bad = p+2*q+4*(p^q)
        edges = [(0,1)]*3 + [(0,0)]*(d-2)
        free = [0,1]+list(range(3,d+1))
        for level in range(d+1):
            for prefix in product(range(2),repeat=level):
                found = cographic(2,edges,[((0,1,2),bad)],list(zip(free,prefix)))
                if found is None:
                    yield prefix,None
                else:
                    w = project([1<<i for i in free],found)
                    z = pull(w)
                    require(not self.failure(z),"bad cographic restoration")
                    yield prefix,self.selectors(z)

class WeightedSelectors:
    """Exact primary ranks on either comparison, including every private word."""
    def __init__(self,system,*,bond=False):
        reader = self.reader = system.reader
        self.uniform = None
        self.blocks = []
        if bond:
            self.prefixes = list(system.one_bond())
            for prefix,w in self.prefixes:
                if w is not None and len(prefix)==system.dimension:
                    self.blocks.append((reader.weight(w),w))
        elif all(len(set(g.values()))==1 for g in reader.groups.values()):
            self.uniform = system
            self.scale = 1
            for g in reader.groups.values():
                self.scale *= next(iter(g.values()))
            self.total = self.scale*system.count
            return
        else:
            # This arm pays for EVERY feasible selector setting.
            for j in range(system.count):
                w = system.unrank(j)
                self.blocks.append((reader.weight(w),w))
        self.total = sum(size for size,_ in self.blocks)

    def primary(self,index):
        require(0<=index<self.total,"bad primary index")
        if self.uniform is not None:
            digit,j = divmod(index,self.scale)
            return self.reader.complete(self.uniform.unrank(digit),j)
        for size,w in self.blocks:
            if index<size:
                return self.reader.complete(w,index)
            index -= size
        raise ArithmeticError("missing weighted selector")

    def selection(self,index):
        """The last index identifies the unmarked cover."""
        return self.reader.numbered(None if index==self.total else self.primary(index))

    def floor_coin(self,rng):
        return int(rng.randrange(self.total+1)<self.total)

    def draw(self,rec,rng):
        """Use the original physical record, including its thermal correction."""
        g = self.reader.guard
        require(g is not None and tuple(rec.triples)==g.triples and
                (rec.marker,rec.inverted)==(g.marker,g.inverted),"different measured input")
        return exact_pair(self.floor_coin,rec,rng)
