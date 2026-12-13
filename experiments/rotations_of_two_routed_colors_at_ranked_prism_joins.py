"""Read the hidden equality circuits and retain multiplicities of local matchings."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import permutations

from networkx.utils import UnionFind


def prune(vertices,edges):
    """A positive certificate. Decline if no twin or pendant move remains."""
    adj = {v:set() for v in vertices}
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    while adj:
        twins = {}
        for u,neighbors in adj.items():
            if not neighbors:
                action,v = "isolate",None
                break
            if len(neighbors)==1:
                action,v = "leaf",next(iter(neighbors))
                break
            for joint in (False,True):
                key = joint,frozenset(neighbors|{u} if joint else neighbors)
                if key in twins:
                    action,v = ("clique" if joint else "independent"),twins[key]
                    break
                twins[key] = u
            else:
                continue
            break
        else:
            raise ValueError("no pendant or twin reduction remains")
        yield action,u,v
        for w in adj.pop(u):
            adj[w].remove(u)


def take(rng,weights):
    """Choose a labelled alternative in proportion to integer mass."""
    n = sum(weights)
    if not n:
        raise ValueError("no completion in this marker sector")
    k = rng.randrange(n)
    for i,c in enumerate(weights):
        if k<c:
            return i
        k -= c
    raise ArithmeticError("incomplete weight list")


class IndependentWeights:
    """Weights are pairs (inactive, active); loops force inactivity."""

    def __init__(self,weights,edges):
        self.weights = dict(weights)
        self.edges = set()
        for a,b in edges:
            if a==b:
                self.weights[a] = (self.weights[a][0],0)
            else:
                self.edges.add((min(a,b),max(a,b)))
        self.script = tuple(prune(self.weights,self.edges))

    def run(self,pins,*,rng=None):
        w = self.weights.copy()
        for i,t in pins.items():
            a,b = w[i]
            w[i] = (0,b) if t else (a,0)
        scalar = 1
        stack = []
        for op,u,v in self.script:
            x,y = w.pop(u)
            if v is None:
                scalar *= x+y
                stack.append((op,u,v,(x,y)))
                continue
            a,b = w[v]
            if op=="leaf":
                w[v] = (a*(x+y),b*x)
                stack.append((op,u,v,(x,y)))
            else:
                choices = (x*b,y*a,y*b if op=="independent" else 0)
                w[v] = (x*a,sum(choices))
                stack.append((op,u,v,choices))
        if rng is None:
            return scalar
        if not scalar:
            raise ValueError("inconsistent pins")
        word = {}
        for op,u,v,choices in reversed(stack):
            if v is None or op=="leaf":
                word[u] = 0 if v is not None and word[v] else take(rng,choices)
            elif not word[v]:
                word[u] = 0
            else:
                word[u],word[v] = ((0,1),(1,0),(1,1))[take(rng,choices)]
        return word


@dataclass
class Block:
    edges: tuple
    # (color with two local edges, color on the missing corner, missing edge label)
    routes: tuple
    rotations: tuple


def pieces(triples):
    fibers = defaultdict(list)
    for e,row in enumerate(triples):
        if len(row)!=3:
            raise ValueError("expected three labels per edge")
        for i,x in enumerate(row):
            fibers[i,x].append(e)
    if any(len(edges)!=3 for edges in fibers.values()):
        raise ValueError("each named row must have three labelled choices")

    consumed = set()
    for start in range(len(triples)):
        if start in consumed:
            continue
        rights = [triples[e][1] for e in fibers[0,triples[start][0]]]
        block = tuple(sorted(e for r in rights for e in fibers[1,r]))
        lefts = list(dict.fromkeys(triples[e][0] for e in block))
        pairs = {(triples[e][0],triples[e][1]):e for e in block}
        if len(pairs)!=9 or len(lefts)!=3 or not consumed.isdisjoint(block):
            raise ValueError("expected separate complete three by three projections")
        consumed.update(block)
        table = defaultdict(list)
        for e in block:
            table[triples[e][2]].append(e)
        full = set()
        routes = []
        for color,row in table.items():
            if any(len({triples[e][i] for e in row})!=len(row) for i in (0,1)):
                raise ValueError("local color repeats a matching endpoint")
            if len(row)==3:
                full.add(color)
            if len(row)==2:
                a = next(x for x in lefts if all(x!=triples[e][0] for e in row))
                b = next(x for x in rights if all(x!=triples[e][1] for e in row))
                e = pairs[a,b]
                single = triples[e][2]
                if len(table[single])!=1:
                    raise ValueError("the missing corner is not a routed singleton")
                routes.append((color,single,e))
        if (not full or len(full)+len(routes)!=3 or
                len({e for _,_,e in routes})!=len(routes)):
            raise ValueError("expected at least one private color and paired routes")
        rotations = []
        for p in permutations(rights):
            choice = tuple(pairs[x,y] for x,y in zip(lefts,p,strict=True))
            c = Counter(triples[e][2] for e in choice)
            if all(c[t]==1 for t in full):
                rotations.append(choice)
        if len(rotations)!=3 or sorted(e for r in rotations for e in r)!=list(block):
            raise ValueError("local choices do not separate into three rotations")
        yield Block(block,tuple(routes),tuple(rotations))


class RotationFactors:
    """Read the circuits, local rotations and flag weights, without graph pruning."""

    def __init__(self,triples,marker):
        self.triples = tuple(tuple(row) for row in triples)
        if not 0<=marker<len(self.triples):
            raise ValueError("unknown marker edge")
        self.marker = marker
        self.blocks = tuple(pieces(self.triples))
        link = {a:b for block in self.blocks for a,b,_ in block.routes}
        if set(link)!=set(link.values()):
            raise ValueError("routed colors do not form directed cycles")
        eq = UnionFind(link)
        for a,b in link.items():
            eq.union(a,b)
        self.circuits = sum(1 for _ in eq.to_sets())
        for block in self.blocks:
            if len(block.routes)==2:
                (a,_,i),(b,_,j) = block.routes
                if any(i in r and j in r for r in block.rotations):
                    eq.union(a,b)
        index = {}
        group = {c:index.setdefault(eq[c],len(index)) for c in link}
        self.group = group
        weights = {g:(1,1) for g in range(len(index))}
        edges = []
        self.tables = []
        self.scalar = 1
        for block in self.blocks:
            ids = tuple(group[a] for a,b,j in block.routes)
            local = defaultdict(list)
            for r in block.rotations:
                state = tuple(int(j in r) for a,b,j in block.routes)
                if len(ids)==2 and ids[0]==ids[1] and state[0]!=state[1]:
                    continue
                local[state].append(r)
            if not ids:
                self.scalar *= len(local[()])
            elif len(set(ids))==1:
                g = ids[0]
                a,b = weights[g]
                weights[g] = (a*len(local.get((0,)*len(ids),())),
                              b*len(local.get((1,)*len(ids),())))
            else:
                if Counter({k:len(v) for k,v in local.items()})!={(0,0):1,(0,1):1,(1,0):1}:
                    raise ArithmeticError("unexpected binary rotation weights")
                edges.append(ids)
            if marker in block.edges:
                self.at = len(self.tables)
            self.tables.append((ids,dict(local)))
        self.weights = weights
        self.edges = tuple(edges)


class RoutedLatin(RotationFactors):
    """Exact counts from labelled arcs, even when equality joins different routes.

    No ordering of the two endpoint classes or the colors within a block is needed.
    A failed recognition or reduction test is an abstention.
    """

    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        self.independent = IndependentWeights(self.weights,self.edges)
        sites,marks = self.tables[self.at]
        self.options = []
        for state,rs in marks.items():
            pins = dict(zip(sites,state,strict=True))
            z = self.scalar*self.independent.run(pins)
            count,rem = divmod(z,len(rs))
            if rem:
                raise ArithmeticError("local completion multiplicity does not divide")
            for r in rs:
                self.options.append((pins,r,count))
        if sum(c for _,_,c in self.options)!=self.scalar*self.independent.run({}):
            raise ArithmeticError("marker alternatives do not partition the law")

    def counts(self):
        return tuple(sum(c for _,r,c in self.options if (self.marker in r)==value)
                     for value in (False,True))

    def draw(self,rng,*,bit=None):
        j = take(rng,[c if bit is None or (self.marker in r)==bit else 0
                      for _,r,c in self.options])
        pins,mark,_ = self.options[j]
        values = self.independent.run(pins,rng=rng)
        picked = []
        for i,(sites,rows) in enumerate(self.tables):
            if i==self.at:
                picked.extend(mark)
            else:
                picked.extend(rng.choice(rows[tuple(values[v] for v in sites)]))
        return tuple(sorted(picked))

    def verify(self,picked):
        if any(e<0 or e>=len(self.triples) for e in picked):
            return False
        return (len(picked)*3==len(self.triples) and
                all(len({self.triples[e][i] for e in picked})==len(picked) for i in range(3)))
