"""Acquire the program and all local weights from signed stars and ordered measurement groups."""
from collections import defaultdict
from itertools import product

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from conditioned_cyclic_planar_sat_spin_words import edge_options
from linear_positive_triples_on_a_programmable_prism import Program, literal, valid
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import MatchComponent, ReceivedMatchingReference


def acquired_links(native,ref,measurements,tap):
    """Read consecutive thirty-pair packets. Lane order and pair orientation are arbitrary."""
    inv = {}
    offsets = {}
    for i,v in enumerate(ref.nodes):
        q = ref.gauge[v]
        for j in indices(ref.bundles[v]):
            label = native.mapping[native.sites[j]]
            inv[abs(label)] = i
            q ^= int(label>0)
        offsets[i] = q
    groups,remainder = divmod(len(measurements)-14,30)
    if remainder or groups<2 or (groups-2)%36 or len(tap)!=2:
        raise ValueError("incorrect number of physical measurements")
    sites = [v for pair,_ in measurements for v in pair]+list(tap)
    if (len(sites)!=2*len(measurements)+2 or len(set(sites))!=len(sites) or
            not inv.keys()>=set(sites)):
        raise ValueError("expected disjoint free names and an untouched tap")
    links = []
    for i in range(groups):
        segment = measurements[30*i:30*(i+1)]
        pair, = set(tuple(sorted((inv[a],inv[b]))) for (a,b),_ in segment)
        u,v = pair
        if u==v:
            raise ValueError("expected two distinct whole bundles")
        rhs = sum(t for _,t in segment)%2
        links.append((u,v,rhs^offsets[u]^offsets[v]))
    probe, = set(inv[v] for v in sites[60*groups:])
    delta = sum(t for _,t in measurements[-14:])%2
    return tuple(links),(probe,delta^offsets[probe])


def block(n,pos):
    if pos<n:
        raise ValueError("a service wire uses an endpoint")
    return (pos-n)//12


def shape(n,links,probe):
    size = (len(links)-2)//4
    which = {}
    for i,(a,b,_) in enumerate(links[2:2+size],1):
        for v in (a,b):
            e = block(n,v)
            if e in which:
                raise ValueError("overlapping source edge chains")
            which[e] = i
    rows,arms = [],[]
    for j in range(size):
        row,ports = [],[]
        for u,v,t in links[2+size+3*j:5+size+3*j]:
            if block(n,u) not in which:
                u,v = v,u
            if block(n,u) not in which or block(n,v) in which:
                raise ValueError("expected one chain port and one service port")
            row.append(which[block(n,u)])
            ports.append((u,v,t))
        rows.append(tuple(row))
        arms.append(ports)
    marker = which.get(block(n,probe[0]))
    if marker not in (1,4):
        raise ValueError("missing marker in first row")
    p = Program(tuple((r[0]-1)//3 for r in rows[2*size//3:]),marker==1)
    if p.circuit().clauses!=tuple(rows):
        raise ValueError("service order is not the linear rotation")
    return p,arms


class LinearShore:
    """All nonempty cases expose the received truth groups and an indexed lift."""
    def __init__(self,law,old,links,probe,program,arms):
        self.old,self.n,self.program = old,law.n,program
        self.options = [edge_options(0,(old>>u)&1,(old>>v)&1,(0,)*12)[1][0]
                        for u,v in law.ends]
        if any(len(s)!=3 for s in self.options):
            raise ValueError("expected exactly three ground options at each edge")

        def edge(v):
            return block(law.n,v)

        def bit(v,w):
            return w>>((v-law.n)%12)&1

        controls = sorted({edge(v) for x,y,_ in links[:2] for v in (x,y)})
        if len(controls)!=3:
            raise ValueError("incomplete controls")
        calibration = 0
        for trial in product(*(self.options[j] for j in controls)):
            w = dict(zip(controls,trial,strict=True))
            calibration += all(bit(a,w[edge(a)])^bit(b,w[edge(b)])==t for a,b,t in links[:2])
        if calibration==0:
            self.active = False
            return
        if calibration!=27:
            raise ValueError("expected free control fillings on the chosen shore")
        self.active = True
        self.service = []
        used = set(controls)
        g = program.circuit()
        self.circuit = g
        uses = defaultdict(list)
        for ports,row in zip(arms,g.clauses,strict=True):
            j, = set(edge(v) for _,v,_ in ports)
            if j in used:
                raise ValueError("service edge reused")
            used.add(j)
            cols = [tuple(bit(v,w) for w in self.options[j]) for _,v,_ in ports]
            phases = tuple(int(sum(col)>=2) for col in cols)
            table = {tuple(col[i]^phase for col,phase in zip(cols,phases,strict=True)):w
                     for i,w in enumerate(self.options[j])}
            if len(table)!=3 or any(sum(z)!=1 for z in table):
                raise ValueError("service columns do not test exact-one")
            self.service.append((j,row,table))
            for name,(a,_,t),offset in zip(row,ports,phases,strict=True):
                uses[name].append((a,t^offset))
        self.source = []
        for name,(a,b,t) in enumerate(links[2:2+g.variables],1):
            j,k = edge(a),edge(b)
            if j==k or j in used or k in used:
                raise ValueError("source edge reused")
            used.update((j,k))
            options = ([],[])
            for x,y in product(self.options[j],self.options[k]):
                if bit(a,x)^bit(b,y)!=t:
                    continue
                words = {j:x,k:y}
                truth, = {bit(v,words[edge(v)])^offset for v,offset in uses[name]}
                if name==g.marker:
                    u,offset = probe
                    if bit(u,words[edge(u)])^offset != truth^program.inverted:
                        raise ValueError("tap sign inconsistent with the calibrated source")
                options[truth].append((x,y))
            if tuple(map(len,options))!=(2,2):
                raise ValueError("biased source multiplicity")
            self.source.append((j,k,options))
        # Calibration accepts all 27 fillings on this shore. Sample these edges too.
        self.free = sorted(set(range(len(law.ends)))-(used-set(controls)))
        self.unit = (1<<g.variables)*3**len(self.free)
        self.component = None
        if program.advances(2):
            graph = nx.empty_graph(program.m)
            edges = []
            for i,j in program.cycles():
                graph.add_edge(i//3,j//3)
                edges.append((i//3,j//3,i,1))
            self.component = MatchComponent(graph,edges)

    def lift(self,word,rng):
        if not valid(self.circuit,word):
            raise ValueError("not a service assignment")
        fills = {}
        for j,row,table in self.service:
            fills[j] = table[tuple(literal(word,x) for x in row)]
        for name,(j,k,options) in enumerate(self.source,1):
            fills[j],fills[k] = rng.choice(options[literal(word,name)])
        for j in self.free:
            fills[j] = rng.choice(self.options[j])
        return self.old | sum(w<<(self.n+12*j) for j,w in fills.items())

    def mass(self,count):
        if self.component is None:
            raise ValueError("not a two-color program of 2-cycles")
        return self.unit*count(self.component.matrix)

    def draw(self,count,rng):
        if self.component is None:
            raise ValueError("not a two-color program of 2-cycles")
        word = 0
        for i in self.component.draw(count,rng):
            for slot in (i,self.program.successor[i]):
                row,col = divmod(slot,3)
                for j in range(3):
                    word |= 1<<(9*row+3*((col+j)%3)+j)
        return self.lift(word,rng)


class OrderedLinearReference(ReceivedMatchingReference):
    """The inherited thermal sampler applies only to programs advancing in two colors."""
    def __init__(self,reader,pins,observations,tap,*,weight=None):
        frame = reader.read_pins(pins)
        self.ref = reader.condition(frame) if weight is None else reader.condition(frame,weight)
        self.law = law = self.ref.spins
        if law.uncut or law.field:
            raise ValueError("expected homogeneous bipartite ground")
        links,probe = acquired_links(reader.native,self.ref,observations,tap)
        self.program,arms = shape(law.n,links,probe)
        self.fiber = NamedParityFiber(reader.native,self.ref,observations)
        if len(self.fiber.logical)!=len(links) or len(self.fiber.lanes)!=29*len(links)+14:
            raise ArithmeticError("unexpected signed pair elimination rank")
        pair = [LinearShore(law,old,links,probe,self.program,arms)
                for old in (law.shore,law.shore^((1<<law.n)-1))]
        self.shore, = (s for s in pair if s.active)
        self.shores = [self.shore]
