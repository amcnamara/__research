"""Degree tests on actual residual words during quadratic radical back-substitution."""
from itertools import product

from frobenius_fiber_contrasts import project
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin
from product_readout import moment_masks
from semilinear_shift_grouping import bits, linear


class Moments:
    """Pack squarefree evaluation rows. Preserve original witnesses at independent pivots."""
    def __init__(self, n, d):
        self.masks = moment_masks(n,min(n,d))
        self.all = (1<<len(self.masks))-1
        self.excludes = [self.all]*n
        for j,m in enumerate(self.masks):
            for i in bits(m):
                self.excludes[i] ^= 1<<j

    def row(self, x):
        r = self.all
        for i in bits(x^((1<<len(self.excludes))-1)):
            r &= self.excludes[i]
        return r

    def basis(self, points):
        pivots = {}
        kept = []
        for point in points:
            v = self.row(point)
            while v:
                i = v.bit_length()-1
                if i not in pivots:
                    pivots[i] = v
                    kept.append(point)
                    break
                v ^= pivots[i]
        return kept


def cut_basis(join,moments):
    """Take unions of child-cell products, retaining an evaluation basis after each merge."""
    net = join.network
    if not net.count():
        return []
    kept = []
    for k,cut in enumerate(net.cuts):
        cells = {}
        for key,(count,payload) in net.cache[k].items():
            if cut.children:
                a,b = cut.children
                candidates = (x^y for _,l,r in payload for x,y in product(kept[a][l],kept[b][r]))
            else:
                group = net.inputs[next(iter(cut.sites))]
                candidates = (linear(group,payload.unrank_bits(i)) for i in range(count))
            cells[key] = moments.basis(candidates)
        kept.append(cells)
    return kept[-1][0,0]


def point_list(join,d,limit):
    core = join.core
    n = len(core.basis)
    if core.empty:
        return []
    extra = core.free_radical_bits+join.summary.free
    moments = Moments(n+extra,2*d)
    if join.network is None:
        return moments.masks[:]
    net = join.network
    if max(net.width,max(net.ranks),max(map(len,net.inputs))) > limit:
        raise ValueError("cut or leaf exceeds the logarithmic limit")
    points = cut_basis(join,moments)
    for i in range(n,n+extra):
        points = moments.basis(v^t for v in points for t in (0,1<<i))
    return points


class ExcessDegree(ValueError):
    """An even subset killing every degree-d test but detecting one coordinate."""
    def __init__(self, layer, position, points):
        self.layer,self.position,self.points = layer,position,tuple(points)
        super().__init__(f"layer {layer}, coordinate {position} exceeds the degree budget")


def interpolation_relations(points,moments):
    """A basis for dependencies among the degree-d sample rows."""
    piv = {}
    for j,x in enumerate(points):
        m = moments.row(x)
        support = 1<<j
        while m:
            i = m.bit_length()-1
            if i not in piv:
                piv[i] = m,support
                break
            row,used = piv[i]
            m ^= row
            support ^= used
        if not m:
            yield support


def boundary_layers(join,points):
    core = join.core
    mask = (1<<len(core.basis))-1
    words = [core.origin^linear(core.basis,t&mask) for t in points]
    cursor = len(core.basis)
    for masks,directions,inverse,free in reversed(core.radical_steps):
        for j,t in enumerate(points):
            seed = (t>>cursor)&((1<<len(free))-1)
            rhs = project(masks,join.summary.evaluate(words[j]))
            words[j] ^= linear(directions,inverse(rhs)^linear(free,seed))
        cursor += len(free)
        yield tuple(words)


class RestoredObservations:
    """Read signs on original boundary or private names, with a certificate on failure."""
    def __init__(self, boundary, blocks, degree=1, *, tree=None):
        if type(degree) is not int or degree<1:
            raise ValueError("expected a positive fixed degree bound")
        self.join = join = CoupledJoin(boundary,blocks,tree=tree)
        self.labels = set(join.summary.boundary)
        for block in join.blocks:
            self.labels.update(block.names)
        length = len(self.labels)+sum(len(block.rows) for block in join.blocks)
        core = join.core
        self.n = n = len(core.basis)
        self.degree = degree
        self.parameters = n+core.free_radical_bits+join.summary.free
        self.points = point_list(join,degree,max(1,length.bit_length()))
        self.witnesses = []
        if not self.points:
            return
        tests = list(interpolation_relations(self.points,Moments(self.parameters,degree)))
        for layer,words in enumerate(boundary_layers(join,self.points),1):
            for support in tests:
                excess = linear(words,support)
                if excess:
                    raise ExcessDegree(layer,excess.bit_length()-1,
                                       (self.points[i] for i in bits(support)))
        # The private section may have degree 2d. End with a basis in raw Boolean coordinates.
        ordered = tuple(sorted(self.labels))
        pivots = {}
        for t in self.points:
            word = self.entry(t)
            v = 1 | sum(word[x]<<i for i,x in enumerate(ordered,1))
            while v:
                i = v.bit_length()-1
                if i not in pivots:
                    pivots[i] = v
                    self.witnesses.append(word)
                    break
                v ^= pivots[i]

    def entry(self,point):
        state = point&((1<<self.n)-1)
        return self.join._restore(state,point>>self.n)

    def outcomes(self,labels):
        """One fully checked word per attainable XOR value. Absence decides impossibility."""
        labels = tuple(labels)
        if not self.labels.issuperset(labels):
            raise ValueError("unknown original name")
        out = {}
        for word in self.witnesses:
            bit = sum(word[v] for v in labels)%2
            if bit not in out:
                out[bit] = word.copy()
            if len(out)==2:
                break
        return out
