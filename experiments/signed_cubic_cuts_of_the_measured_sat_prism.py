"""Exact draws from frustrated, inferred cubic cut laws on a matched SAT prism."""

from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm

from binary_column_base_packing import LinearBasis, dual_units, set_bits
from exact_draws_by_interval_refinement_on_mixed_prism_ports import thermal
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import (
    CutWork, MeasuredCutReference, choose, verify_frame,
)
from information_bases_on_surviving_measured_prism_shores import InformationShore, preferred
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference, rational_index


def circuits(columns,omit=()):
    span = LinearBasis()
    for i,m in enumerate(columns):
        if i in omit:
            continue
        rest,used = span.reduce(m)
        if rest:
            span.insert(m,i)
        else:
            yield used^(1<<i)


def connected_after(columns,cut):
    """Graphic deletion (not cographic deletion). Join fundamental circuit members."""
    parent = list(range(len(columns)))
    def find(v):
        while v!=parent[v]:
            v = parent[v]
        return v
    for row in circuits(columns,cut):
        a,*others = set_bits(row)
        for b in others:
            parent[find(b)] = find(a)
    return len({find(i) for i in range(len(parent)) if i not in cut})==1


def triples(columns):
    check = [0]*len(columns)
    for j,row in enumerate(circuits(columns)):
        for i in set_bits(row):
            check[i] |= 1<<j
    by = defaultdict(list)
    for i,c in enumerate(check):
        by[c].append(i)
    return [(a,b,c) for a,b in combinations(range(len(columns)),2)
            for c in by.get(check[a]^check[b],()) if c>b]


def cubic_edges(columns,h):
    cuts = triples(columns)
    if not cuts:
        raise ValueError("no weight-three words")
    clean = cuts if 3*len(cuts)==2*len(columns) else [c for c in cuts if connected_after(columns,c)]
    pairs = [[] for _ in columns]
    for i,cut in enumerate(clean):
        for j in cut:
            pairs[j].append(i)
    if any(len(pair)!=2 for pair in pairs):
        raise ValueError("no cubic presentation from the detected stars")
    edges = tuple(tuple(p) for p in pairs)
    if len(set(edges))!=len(edges):
        raise ValueError("expected a simple cubic graph")
    basis,inverse = verify_frame(columns,h,edges)
    return len(cuts),edges,basis,inverse


def vertex_pair(neighbors,values):
    correct = sum((values[u]^b)==0 for u,b in neighbors)
    return 1<<correct,1<<(len(neighbors)-correct)


class Kernel:
    """Empty, partial and full graphs use the same rational marginal update."""
    def __init__(self,vertices,factors,eliminate=None):
        self.vertices = vertices
        graph = {v:[] for v in vertices}
        for u,v,b in factors:
            graph[u].append((v,b))
            graph[v].append((u,b))
        if eliminate is None:
            if max(map(len,graph.values()),default=0)>3:
                raise ValueError("maximum degree above three")
            active = set(vertices)
            self.removed = {}
            for v in vertices:
                if v in active:
                    self.removed[v] = graph[v]
                    active.difference_update(u for u,b in graph[v])
                    active.remove(v)
        else:
            self.removed = {v:graph[v] for v in eliminate}
            if max(map(len,graph.values()),default=0)>4 or any(
                len(row)>3 or any(u in self.removed for u,b in row)
                for row in self.removed.values()
            ):
                raise ValueError("expected independent degree-at-most-three eliminations")
        active = set(vertices)-self.removed.keys()
        self.left = tuple(sorted(active))
        self.rules = {}
        for v in self.left:
            direct = [(u,b) for u,b in graph[v] if u in active]
            stars = [graph[u] for u,b in graph[v] if u not in active]
            sites = sorted(({u for u,_ in direct}|{u for star in stars for u,_ in star})-{v})
            probs = []
            for bits in range(1<<len(sites)):
                values = {u:bits>>i&1 for i,u in enumerate(sites)}
                pair = list(vertex_pair(direct,values))
                for color in (0,1):
                    values[v] = color
                    for star in stars:
                        pair[color] *= sum(vertex_pair(star,values))
                probs.append(Fraction(pair[1],sum(pair)))
            influence = sum(max(abs(p-probs[i^(1<<j)]) for i,p in enumerate(probs))
                            for j in range(len(sites)))
            if influence>Fraction(8,9):
                raise ArithmeticError("marginal influence exceeds the analytic bound")
            den = lcm(*(p.denominator for p in probs))
            self.rules[v] = sites,den,tuple(int(den*p) for p in probs),influence

    def update(self,values,v,coin):
        sites,den,nums,_ = self.rules[v]
        extensions = [0]
        for i,u in enumerate(sites):
            if u not in values:
                extensions += [x|(1<<i) for x in extensions]
            elif values[u]:
                extensions = [x|(1<<i) for x in extensions]
        outcomes = {int(coin<nums[x]) for x in extensions}
        if len(outcomes)==1:
            values[v] = outcomes.pop()
        else:
            values.pop(v,None)

    def draw(self,rng,work):
        work.draws += 1
        history = []
        values = {}
        while len(values)<len(self.left):
            for _ in range(max(1,len(history))):
                v = rng.choice(self.left)
                history.append((v,rng.randrange(self.rules[v][1])))
            values = {}
            for v,coin in reversed(history):
                self.update(values,v,coin)
                work.steps += 1
        for v,neighbors in self.removed.items():
            a,b = vertex_pair(neighbors,values)
            values[v] = int(rng.randrange(a+b)>=a)
        return values


@lru_cache(maxsize=64)
def kernel(vertices,factors,eliminate=None):
    return Kernel(vertices,factors,eliminate)


class CubicShore(InformationShore):
    eliminate = None

    def __init__(self,law,old,logical):
        super().__init__(law,old,logical)
        if any(w!=1 for _,_,w in self.costs):
            raise ValueError("require unit net factors")
        columns = [m for m,_,_ in self.costs]
        self.triples,self.edges,self.forest,self.inverse = cubic_edges(columns,self.h)
        self.vertices = tuple(sorted(set(v for e in self.edges for v in e)))
        self.factors = tuple((u,v,b) for (u,v),(_,b,_) in zip(self.edges,self.costs,strict=True))
        self.constant = self.scale<<self.h

    def scaled(self,j,rng,work):
        work.scaled += 1
        if rng.randrange(4)==0:
            return False
        x = kernel(self.vertices,self.factors[:j],self.eliminate).draw(rng,work)
        u,v,b = self.factors[j]
        return x[u]^x[v]!=b

    def coordinate(self,colors):
        return preferred(self.inverse,(colors[self.edges[i][0]]^colors[self.edges[i][1]]
                                       for i in self.forest))

    def draw_exact(self,rng,work):
        y = kernel(self.vertices,self.factors,self.eliminate).draw(rng,work)
        return self.lift(self.coordinate(y),rng)


def correspondence(shores):
    """Recover corresponding masks from the actual carrier sets."""
    if len(shores)!=2 or shores[0].h!=shores[1].h:
        return None
    tags = []
    for s in shores:
        index = {m:i for i,(m,b,w) in enumerate(s.costs)}
        groups = {m:[] for m in index}
        for e,(_,m,_) in s.forms.items():
            if m in groups:
                groups[m].append(e)
        tags.append({tuple(sorted(es)):index[m] for m,es in groups.items()})
    if tags[0].keys()!=tags[1].keys():
        return None
    order = [tags[1][t] for t in sorted(tags[0],key=tags[0].get)]
    columns = [[m for m,b,w in shores[0].costs],[shores[1].costs[i][0] for i in order]]
    signs = [shores[0].costs[i][1]^shores[1].costs[j][1] for i,j in enumerate(order)]
    diffs = list(circuits(columns[0]))
    syndromes = [0]*len(order)
    target = 0
    for i,row in enumerate(diffs):
        for j in set_bits(row):
            syndromes[j] |= 1<<i
            target ^= signs[j]<<i
    masks = [columns[1][i] for i in shores[0].forest]
    try:
        inverse = dual_units(masks)
    except ValueError:
        return None
    for row in diffs:
        image = 0
        for j in set_bits(row):
            image ^= columns[1][j]
        if image:
            return None
    return order,inverse,signs,syndromes,target


def align(shores):
    hit = correspondence(shores)
    if hit is None:
        return None
    order,inverse,signs,syndromes,target = hit
    if target:
        if target not in syndromes:
            return None
        omit = syndromes.index(target)
        signs[omit] ^= 1
    else:
        omit = None
    shift = preferred(inverse,(signs[i] for i in shores[0].forest))
    return order,omit,inverse,shift


def aligned_ground(shores,alignment,rng,work):
    order,omit,inverse,shift = alignment
    base = shores[0]
    selected = tuple(edge for j,edge in enumerate(base.factors) if j!=omit)
    while True:
        work.shared += 1
        i = rational_index([s.scale for s in shores],rng)
        colors = kernel(base.vertices,selected,base.eliminate).draw(rng,work)
        if omit is not None:
            u,v,b = base.factors[omit]
            if colors[u]^colors[v]^b^i and rng.randrange(2):
                continue
        if i:
            code = preferred(inverse,(colors[base.edges[j][0]]^colors[base.edges[j][1]]
                                     for j in base.forest))^shift
        else:
            code = base.coordinate(colors)
        return shores[i].lift(code,rng)


def changed_regions(edges,signs):
    """Propose centers of four short odd circuits. The full syndrome is checked later."""
    adj = defaultdict(dict)
    for j,(u,v) in enumerate(edges):
        adj[u][v] = adj[v][u] = j
    votes = Counter()
    vertices = defaultdict(set)
    def visit(path,js):
        for u,j in adj[path[-1]].items():
            if u==path[0] and len(path) in (4,5) and path[1]<path[-1]:
                cycle = js+[j]
                if sum(signs[i] for i in cycle)%2:
                    votes.update(cycle)
                    for i in cycle:
                        vertices[i].update(path)
            elif len(path)<5 and u>path[0] and u not in path:
                visit(path+[u],js+[j])
    for v in adj:
        visit([v],[])
    return {i:vertices[i] for i,w in votes.items() if w==4}


@lru_cache(maxsize=256)
def boundary_table(count,factors,defect,total):
    """Each entry includes all internal and boundary edges, counted once."""
    masses = []
    for exterior in range(1<<(total-count)):
        m,n = 0,0
        for interior in range(1<<count):
            x = interior|(exterior<<count)
            a = sum((x>>u^x>>v^b)&1==0 for u,v,b in factors)
            u,v,b = factors[defect]
            m += 1<<a
            n += 1<<(a+(1 if (x>>u^x>>v^b)&1 else -1))
        masses.append((m,n))
    return tuple(masses)


def boundary_comparison(shores):
    """Price many sign changes by summing small, separated vertex sets."""
    hit = correspondence(shores)
    if hit is None:
        return None
    order,inverse,signs,syndromes,target = hit
    base = shores[0]
    blocks = changed_regions(base.edges,signs)
    if not blocks or any(len(b)>10 for b in blocks.values()):
        return None
    owner = {}
    for j,block in blocks.items():
        target ^= syndromes[j]
        for v in block:
            if v in owner:
                return None
            owner[v] = j
    if target:
        return None
    groups = defaultdict(list)
    for i,(u,v) in enumerate(base.edges):
        if u in owner and v in owner and owner[u]!=owner[v]:
            return None
        if u in owner or v in owner:
            groups[owner.get(u,owner.get(v))].append(i)
    candidates = {0,1}
    tables = []
    for j,block in blocks.items():
        indices = groups[j]
        outside = tuple(sorted({v for i in indices for v in base.edges[i]}-block))
        if len(outside)>4:
            return None
        ids = {v:i for i,v in enumerate(tuple(sorted(block))+outside)}
        terms = tuple((ids[u],ids[v],b) for u,v,b in (base.factors[i] for i in indices))
        masses = boundary_table(len(block),terms,indices.index(j),len(ids))
        candidates = {i for i in candidates if all(pair[i]>=pair[1-i] for pair in masses)}
        if not candidates:
            return None
        tables.append((outside,masses))
    larger = min(candidates)
    if 4*shores[larger].scale<sum(s.scale for s in shores):
        return None
    factors = tuple((u,v,b^(larger and i in blocks)) for i,(u,v,b) in enumerate(base.factors))
    return larger,tables,factors


def boundary_ground(shores,comparison,rng,work):
    larger,tables,factors = comparison
    while True:
        work.shared += 1
        i = rational_index([s.scale for s in shores],rng)
        if i!=larger:
            colors = kernel(shores[0].vertices,factors,shores[0].eliminate).draw(rng,work)
            for outside,masses in tables:
                y = sum(colors[v]<<j for j,v in enumerate(outside))
                if rng.randrange(masses[y][larger])>=masses[y][i]:
                    break
            else:
                # The ratio trial chooses only the shore. Draw a fresh complete word.
                return shores[i].draw_exact(rng,work)
        else:
            return shores[i].draw_exact(rng,work)


class SignedCubicReference(MeasuredCutReference):
    shore_type = CubicShore

    def __init__(self,reader,pins,observations,*,weight=None):
        self.native = reader.native
        self.observations = tuple(observations)
        ReceivedMatchingReference.__init__(self,reader,pins,self.observations,weight=weight)
        self.core = align(self.shores)
        self.comparison = None if self.core else boundary_comparison(self.shores)

    def logical_draw(self,rng,*,work=None):
        if work is None:
            work = CutWork()
        def ground():
            if self.core is not None:
                return aligned_ground(self.shores,self.core,rng,work)
            if self.comparison is not None:
                return boundary_ground(self.shores,self.comparison,rng,work)
            return choose(self.shores,rng,work).draw_exact(rng,work)
        def feasible(x):
            return all((x&row).bit_count()%2==b for _,row,b in self.fiber.logical)
        return thermal(self.law.N,self.law.q,self.law.floor,feasible,
                       self.law.energy,ground,rng,work)


def signed_cubic_pair(printed,pins,observations,query,rng):
    return SignedCubicReference(NumberedCyclicSAT(printed),pins,observations).draw_pair(query,rng)
