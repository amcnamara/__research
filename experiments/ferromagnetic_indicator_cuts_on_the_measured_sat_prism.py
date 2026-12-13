"""Perfect draws for recovered signed cuts of the prism indicator code."""

from dataclasses import dataclass
from fractions import Fraction
from shutil import which
import os

from binary_column_base_packing import LinearBasis, dual_units, set_bits
from exact_draws_by_interval_refinement_on_mixed_prism_ports import thermal
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from information_bases_on_surviving_measured_prism_shores import InformationShore
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference, rational_index
from prism_shore_product_coins import vacant_product_root
from shore_syndrome_intersections_on_numbered_sat_prisms import MeasuredShoreReference
from subcritical_draws_on_reversed_prism_activities import scalar_root


@dataclass
class CutWork:
    rounds: int = 0
    scaled: int = 0
    draws: int = 0
    steps: int = 0
    hot_proposals: int = 0
    collisions: int = 0
    shared: int = 0


def verify_frame(columns,h,edges):
    """Return a basis and inverse. Compare every labelled incidence in both directions."""
    if len(columns)!=len(edges):
        raise ValueError("missing edge in graphic frame")
    names = {x:i for i,x in enumerate(sorted(set(x for uv in edges for x in uv)))}
    incidence = [(1<<names[u])^(1<<names[v]) for u,v in edges]
    basis,span,selected = LinearBasis(),LinearBasis(),[]
    for i,(m,boundary) in enumerate(zip(columns,incidence,strict=True)):
        residual,expr = basis.reduce(m)
        if residual:
            if not span.insert(boundary,len(selected)):
                raise ValueError("dependent forest in graphic frame")
            basis.insert(m,len(selected))
            selected.append(i)
        else:
            for j in set_bits(expr):
                boundary ^= incidence[selected[j]]
            if boundary:
                raise ValueError("incorrect incidence for a dependent label")
    if len(selected)!=h:
        raise ValueError("the biased masks do not span the free letters")
    return selected,dual_units([columns[i] for i in selected])


def standard(columns,indices):
    span = LinearBasis()
    for i in indices:
        span.insert(columns[i],len(span.pivots))
    if any(span.reduce(c)[0] for c in columns):
        raise ValueError("incomplete proposed spanning set")
    return [span.reduce(c)[1] for c in columns]


def recover_frame(columns,h):
    """Tiny cubic cuts and the high-width class need no external recognizer."""
    if not h and not columns:
        return "empty",[]
    if len(set(columns))!=len(columns) or any(c<=0 or c.bit_length()>h for c in columns):
        raise ValueError("expected distinct nonzero columns")
    if h==5 and len(columns)==9:
        stars = []
        for y in range(1,1<<h):
            support = [i for i,c in enumerate(columns) if (y&c).bit_count()%2]
            if len(support)==3:
                stars.append(support)
        edges = [tuple(v for v,row in enumerate(stars) if i in row) for i in range(9)]
        if len(stars)==6 and all(len(e)==2 for e in edges):
            verify_frame(columns,h,edges)
            return "three-edge cuts",edges
    masks = set(columns)
    counts = [sum((a^b) in masks for b in columns)//2 for a in columns]
    candidates = [i for i,count in enumerate(counts) if count>=2]
    span = LinearBasis()
    pivots = [i for i,c in enumerate(columns) if span.insert(c,i)]
    if len(pivots)!=h:
        raise ValueError("the biased masks do not span the free letters")
    for priority,name in ((candidates,"triangle counts"),(pivots,"first basis")):
        if len(priority)!=h:
            continue
        try:
            cols = standard(columns,priority)
        except ValueError:
            continue
        if all(value.bit_count()<=2 for value in cols):
            return name,graphic_edges(cols,h)
    if which(os.environ.get("CMR_GRAPHIC","cmr-graphic")):
        edges = graphic_edges(standard(columns,pivots),h)
        if edges is not None:
            return "CMR graphic",edges
    raise ValueError("no verified labelled graph obtained")


def transition(edges,adjacency,bonds,j,coin):
    """One random edge and a uniform digit 0..3 implement lazy bond Metropolis at p=1/2."""
    bit = 1<<j
    if coin>=2:
        return bonds & ~bit
    if coin==0 or bonds & bit:
        return bonds | bit
    u,v = edges[j]
    seen = {u}
    stack = [u]
    for a in stack:
        for b,flag in adjacency[a]:
            if bonds & flag and b not in seen:
                if b==v:
                    return bonds|bit
                seen.add(b)
                stack.append(b)
    return bonds


def perfect_bonds(edges,rng,work):
    if not edges:
        return 0
    adjacency = {}
    for i,(u,v) in enumerate(edges):
        adjacency.setdefault(u,[]).append((v,1<<i))
        adjacency.setdefault(v,[]).append((u,1<<i))
    history = []
    while True:
        history.extend((rng.randrange(len(edges)),rng.randrange(4)) for _ in range(max(1,len(history))))
        lo,hi = 0,(1<<len(edges))-1
        for j,coin in reversed(history):
            lo = transition(edges,adjacency,lo,j,coin)
            hi = transition(edges,adjacency,hi,j,coin)
            work.steps += 1
        if lo==hi:
            return lo


def cut_letters(vertices,edges,rng,work):
    """The complete vertex list must be retained on a prefix, including isolated vertices."""
    work.draws += 1
    state = perfect_bonds(edges,rng,work)
    neighbors = {u:[] for u in vertices}
    for i in set_bits(state):
        u,v = edges[i]
        neighbors[u].append(v)
        neighbors[v].append(u)
    values = {}
    for u in vertices:
        if u in values:
            continue
        values[u] = rng.randrange(2)
        stack = [u]
        for v in stack:
            for w in neighbors[v]:
                if w not in values:
                    values[w] = values[u]
                    stack.append(w)
    return values


class CutShore(InformationShore):
    """Keep unit net weights and a jointly realizable shift, using only signed checks."""

    def __init__(self,law,old,logical):
        super().__init__(law,old,logical)
        if any(w!=1 for _,_,w in self.costs):
            raise ValueError("expected unit net multiplicity")
        if self.loss(self.witness):
            raise ValueError("frustrated signed preferences")
        columns = [m for m,_,_ in self.costs]
        self.method,self.edges = recover_frame(columns,self.h)
        self.forest,self.inverse = verify_frame(columns,self.h,self.edges)
        self.vertices = sorted(set(v for e in self.edges for v in e))
        self.constant = self.scale<<self.h

    def scaled(self,j,rng,work):
        work.scaled += 1
        if rng.randrange(4)==0:
            return False
        u,v = self.edges[j]
        x = cut_letters(self.vertices,self.edges[:j],rng,work)
        return x[u]!=x[v]

    def draw_coordinate(self,rng,work):
        x = cut_letters(self.vertices,self.edges,rng,work)
        word = self.witness
        for i,unit in zip(self.forest,self.inverse,strict=True):
            a,b = self.edges[i]
            if x[a]!=x[b]:
                word ^= unit
        return word

    def draw_exact(self,rng,work):
        return self.lift(self.draw_coordinate(rng,work),rng)


def choose(shores,rng,work):
    """Exact direct product of edge insertion ratios. Neither list is reciprocated."""
    if len(shores)==1:
        return shores[0]
    if len(shores)!=2:
        raise ValueError("expected one or two surviving shores")
    maximum = max(s.constant for s in shores)
    power = 1<<(max(1,*(len(s.edges) for s in shores))-1).bit_length()
    pos = 0
    while abs(pos)<power:
        while True:
            work.rounds += 1
            i = rng.randrange(2)
            s = shores[i]
            if not scalar_root(Fraction(s.constant,maximum),power,rng):
                continue
            if vacant_product_root(lambda j:s.scaled(j,rng,work),len(s.edges),power,rng):
                pos += 1 if i else -1
                break
    return shores[int(pos>0)]


def shared_core(shores):
    """Find a common basis by the received old-edge incidences, then check every cost."""
    if len(shores)!=2 or shores[0].h!=shores[1].h:
        return None
    h = shores[0].h
    tags = []
    for s in shores:
        support = {m:[] for m,_,_ in s.costs}
        for e,(_,m,_) in s.forms.items():
            if m in support:
                support[m].append(e)
        tags.append({tuple(sorted(es)):m for m,es in support.items()})
    spans = [LinearBasis(),LinearBasis()]
    bases = [[],[]]
    def key(tag):
        degree = min(sum((t[tag]^m) in masks for m in masks)
                     for t,masks in zip(tags,sets,strict=True))
        return -degree,tag
    sets = [set(t.values()) for t in tags]
    for tag in sorted(tags[0].keys()&tags[1].keys(),key=key):
        if all(a.reduce(t[tag])[0] for a,t in zip(spans,tags,strict=True)):
            for a,b,t in zip(spans,bases,tags,strict=True):
                a.insert(t[tag],len(b))
                b.append(t[tag])
    if len(bases[0])!=h:
        return None
    costs = [{a.reduce(m)[1]:i for i,(m,_,_) in enumerate(s.costs)}
             for s,a in zip(shores,spans,strict=True)]
    common = costs[0].keys() & costs[1].keys()
    extra = [sorted(table.keys()-common) for table in costs]
    if max(map(len,extra))>shores[0].n.bit_length():
        return None
    edges = {m:shores[0].edges[costs[0][m]] for m in common}
    return edges,extra,[dual_units(b) for b in bases]


def shared_ground(shores,core,rng,work):
    edges,extra,units = core
    while True:
        work.shared += 1
        i = rational_index([s.scale for s in shores],rng)
        x = cut_letters(shores[0].vertices,list(edges.values()),rng,work)
        coordinates = 0
        word = shores[i].witness
        for j,unit in enumerate(units[i]):
            u,v = edges[1<<j]
            if x[u]^x[v]:
                word ^= unit
                coordinates |= 1<<j
        loss = sum((coordinates&m).bit_count()%2 for m in extra[i])
        if not rng.randrange(1<<loss):
            return shores[i].lift(word,rng)


class MeasuredCutReference(ReceivedMatchingReference):
    shore_type = CutShore
    _checked_tap = MeasuredShoreReference._checked_tap
    draw_pair = MeasuredShoreReference.draw_pair

    def __init__(self,reader,pins,observations,*,weight=None):
        self.native = reader.native
        self.observations = tuple(observations)
        super().__init__(reader,pins,self.observations,weight=weight)
        self.core = shared_core(self.shores)

    def logical_draw(self,rng,*,work=None):
        if work is None:
            work = CutWork()
        def ground():
            if self.core is not None:
                return shared_ground(self.shores,self.core,rng,work)
            return choose(self.shores,rng,work).draw_exact(rng,work)
        def feasible(x):
            return all((x&row).bit_count()%2==b for _,row,b in self.fiber.logical)
        return thermal(self.law.N,self.law.q,self.law.floor,feasible,
                       self.law.energy,ground,rng,work)


def measured_cut_pair(printed,pins,observations,query,rng):
    return MeasuredCutReference(NumberedCyclicSAT(printed),pins,observations).draw_pair(query,rng)
