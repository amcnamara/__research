"""Support and positive atom bounds for connected pieces of a closed four-digit source."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import SystemRandom

from rigid_forests_in_quaternary_root_sampling import RigidForest
from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, DIGITS, convolve, point, quotient, suppress_regions,
)


@dataclass(frozen=True)
class PortSupport:
    ports: tuple
    words: frozenset
    minimum: F

    @property
    def density(self):
        return F(len(self.words),4**len(self.ports))


def combine(left, right):
    """One positive summand per compatible internal digit word."""
    shared = tuple(sorted(set(left.ports) & set(right.ports)))
    if not shared:
        raise ValueError("the two pieces need a connecting register")
    a = tuple(p for p in left.ports if p not in shared)
    b = tuple(p for p in right.ports if p not in shared)
    lslots = [left.ports.index(p) for p in shared+a]
    rslots = [right.ports.index(p) for p in shared+b]
    size = len(shared)
    by_inner = defaultdict(list)
    for word in right.words:
        permuted = tuple(word[i] for i in rslots)
        by_inner[permuted[:size]].append(permuted[size:])
    counts = defaultdict(int)
    for word in left.words:
        permuted = tuple(word[i] for i in lslots)
        for external in by_inner.get(permuted[:size],()):
            counts[permuted[size:]+external] += 1
    minimum = min(counts.values(),default=0)*left.minimum*right.minimum/4**(size-1)
    density = F(len(counts),4**(len(a)+len(b)))
    if b and density == left.density:
        minimum = max(minimum,left.minimum)
    if a and density == right.density:
        minimum = max(minimum,right.minimum)
    return PortSupport(a+b,frozenset(counts),minimum)


def scalar_on_tree(factors, tree, external=()):
    """Leaves name different vertices. Every proper merge leaves a port on both sides."""
    used = set()
    stack = [(tree,False,True)]
    values = []
    width = 0
    while stack:
        expression, ready, final = stack.pop()
        if isinstance(expression,int):
            if expression in used:
                raise ValueError("duplicate leaf")
            used.add(expression)
            val = factors[expression]
        elif not ready:
            a,b = expression
            stack.extend(((expression,True,final),(b,False,False),(a,False,False)))
            continue
        else:
            right, left = values.pop(), values.pop()
            if not final and (set(left.ports) <= set(right.ports) or set(right.ports) <= set(left.ports)):
                raise ValueError("a child loses its last external port before the final closing")
            val = combine(left,right)
        width = max(width,len(val.ports))
        values.append(val)
    if used != set(factors) or len(values) != 1 or set(values[0].ports) != set(external):
        raise ValueError("the carving must leave exactly the declared external ports")
    return values[0], width


def find_bond_tree(factors, limit):
    """Find a bond carving at fixed boundary width by merging connected shores."""
    vertices = tuple(factors)
    if not vertices:
        raise ValueError("expected a nonempty connected network")
    if max(len(f.ports) for f in factors.values()) > limit:
        return None
    root = vertices[-1]
    if len(vertices)==1:
        return root
    index = {v:i for i,v in enumerate(vertices)}
    full = (1<<len(vertices))-1
    owners = defaultdict(list)
    for v, factor in factors.items():
        for p in factor.ports:
            owners[p].append(v)
    adjacent = [0]*len(vertices)
    for u,v in owners.values():
        adjacent[index[u]] |= 1<<index[v]
        adjacent[index[v]] |= 1<<index[u]

    def connected(mask):
        todo = mask & -mask
        seen = todo
        while todo:
            bit = todo & -todo
            todo ^= bit
            added = adjacent[bit.bit_length()-1] & mask & ~seen
            todo |= added
            seen |= added
        return seen == mask

    known, todo = {}, []
    for v in vertices[:-1]:
        mask = 1<<index[v]
        if connected(full ^ mask):
            known[mask] = (v,frozenset(factors[v].ports))
            todo.append(mask)
    target = full ^ (1<<index[root])
    for current in todo:
        if current == target:
            return (known[current][0],root)
        a, ap = known[current]
        for other in tuple(todo):
            joined = current | other
            if current & other or joined in known:
                continue
            b, bp = known[other]
            ports = ap ^ bp
            if not ap & bp or not ap-bp or not bp-ap or len(ports)>limit:
                continue
            if connected(full ^ joined):
                known[joined] = ((a,b),ports)
                todo.append(joined)
    return None


def rigid_port_factors(charges, edges):
    """Keep whole stochastic rigid components as vertices with a certified port tensor."""
    forest = RigidForest(charges,edges)
    owner = {}
    for v in forest.order:
        parent = forest.parent[v]
        owner[v] = v if parent is None else owner[parent[0]]
    pieces = {r:{} for r in forest.roots}
    internal = {r:{} for r in forest.roots}
    boundary = {r:[] for r in forest.roots}
    for v, r in owner.items():
        pieces[r][v] = charges[v]
    for p, ((u,v),matrix) in enumerate(sorted(edges.items())):
        a,b = owner[u],owner[v]
        if a == b:
            internal[a][u,v] = matrix
        else:
            boundary[a].append((p,u,None))
            boundary[b].append((p,v,matrix))
    return pieces,internal,boundary


def component_factor(charges, edges, boundary):
    """Decide each clamped atom by the degree-three one-component support test."""
    ports = tuple(p for p,_,_ in boundary)
    support = set()
    lower = F(1)
    for word in product(DIGITS,repeat=len(ports)):
        local = dict(charges)
        for digit, (_,v,matrix) in zip(word,boundary):
            extra = point(digit) if matrix is None else matrix[digit]
            local[v] = convolve(local[v],extra)
        witness = RigidForest(local,edges)
        if len(witness.roots) != 1:
            raise ValueError("each port piece must be joined by rigid connections")
        if witness.feasible():
            support.add(word)
            lower = min(lower,witness.lower)
    return PortSupport(ports,frozenset(support),lower if support else F(0))


class SupportedRootLaw(CertifiedTreeDraw):
    """Keep the original tree proposal and expose its certified stopping rule."""

    def draw(self, rng=None):
        if not self.lower:
            raise ValueError("the printed source has no satisfying word")
        return super().draw(rng)

    def bounded_draw(self, confidence, rng=None):
        if type(confidence) is not int or confidence < 1:
            raise ValueError("expected a positive confidence parameter")
        if not self.lower:
            return None
        rng = SystemRandom() if rng is None else rng
        count = -(-confidence//self.lower)
        for _ in range(count):
            word = self.law.tree_trial(rng.randrange(4) for _ in self.law.chords)
            if word is not None:
                return self.law.named_word(word,rng.getrandbits(len(self.law.padding)))
        return None


class BondPortRootLaw(SupportedRootLaw):
    def __init__(self, rows, *, names=None, width=4, tree=None, suppress=True):
        self.law = ClosedQuaternaryLaw(rows,names=names)
        graph = quotient(self.law)
        if suppress:
            graph = suppress_regions(*graph)
        pieces,internal,boundary = rigid_port_factors(*graph)
        if any(len(ports)>width for ports in boundary.values()):
            raise ValueError("a rigid component exceeds the boundary width")
        self.factors = {r:component_factor(pieces[r],internal[r],boundary[r]) for r in pieces}
        if tree is None:
            tree = find_bond_tree(self.factors,width)
        if tree is None:
            raise ValueError("no bond carving at the requested width")
        value, self.width = scalar_on_tree(self.factors,tree)
        if self.width > width:
            raise ValueError("the supplied carving exceeds its width")
        self.lower = value.minimum
