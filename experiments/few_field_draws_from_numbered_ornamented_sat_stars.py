"""Acquire the cubic substitution and sample all ordinary temperature layers at a fixed frame."""

from collections import Counter
from fractions import Fraction
from functools import cache, cached_property
from itertools import combinations

import networkx as nx

from check_original_vertices_after_uniform_planar_sat_buffer_sampling import INTERNAL, edge_minima, local_prices, pairs_selected
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from planar_ordinary_sat_reference_with_separated_pinned_components import BufferedBundleWords
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def acquire_ornaments(graph, *, require_bipartite=True):
    """Recover original vertices, distinct subdivided edges and each actual interior coordinate."""
    if not nx.is_connected(graph) or set(dict(graph.degree).values()) != {3}:
        raise ValueError("the free bundles must form a connected simple cubic graph")
    triangle_edges = nx.Graph()
    for v in graph:
        for a,b in combinations(graph[v],2):
            if a in graph[b]:
                triangle_edges.add_edges_from(((v,a),(v,b),(a,b)))
    ornaments = {}
    removed = set()
    for diamond in nx.connected_components(triangle_edges):
        degrees = dict(graph.subgraph(diamond).degree)
        tips = sorted(v for v,d in degrees.items() if d==2)
        inner = sorted(v for v,d in degrees.items() if d==3)
        if len(diamond)!=4 or len(tips)!=2 or len(inner)!=2:
            raise ValueError("a received triangle lies outside a four-vertex diamond")
        common = (set(graph[tips[0]])&set(graph[tips[1]]))-diamond
        if len(common)!=1:
            raise ValueError("the ornament has no unique subdivision vertex")
        p, = common
        path, = set(graph[p])-set(tips)
        block = (p,*tips,*inner)
        if path in ornaments or not removed.isdisjoint(block):
            raise ValueError("two recovered ornaments overlap")
        ornaments[path] = block
        removed.update(block)
    if not removed.isdisjoint(ornaments):
        raise ValueError("a recovered path lies in an ornament")
    old = sorted(set(graph)-removed-set(ornaments))
    original = nx.MultiGraph()
    original.add_nodes_from(range(len(old)))
    number = {v:i for i,v in enumerate(old)}
    pairs = []
    for path in sorted(ornaments):
        peer, = set(graph[path])&ornaments.keys()
        if path > peer:
            continue
        u, = set(graph[path])&number.keys()
        v, = set(graph[peer])&number.keys()
        if u == v:
            raise ValueError("original-edge loops are outside this substitution")
        pairs.append((number[u],number[v],(path,peer,*ornaments[path],*ornaments[peer])))
        original.add_edge(number[u],number[v])
    ordered = old+[v for _,_,interior in pairs for v in interior]
    if len(ordered)!=len(graph) or set(ordered)!=set(graph) or not old:
        raise ValueError("the printed graph is not tiled by disjoint original edge interiors")
    host_edges = [(min(u,v),max(u,v)) for u,v in graph.edges()]
    rebuilt = []
    for u,v,interior in pairs:
        rebuilt.extend(((old[u],interior[0]),(old[v],interior[1])))
        rebuilt.extend((interior[a],interior[b]) for a,b in INTERNAL)
    if Counter(host_edges)!=Counter(tuple(sorted(e)) for e in rebuilt):
        raise ValueError("the full received edge set differs from the recovered substitution")
    if not nx.check_planarity(original)[0]:
        raise ValueError("the original graph must be planar")
    if require_bipartite and not nx.is_bipartite(original):
        raise ValueError("the original graph must be bipartite")
    return original,tuple(ordered),tuple((u,v) for u,v,_ in pairs)


@cache
def minimizing_interiors(field,s,t):
    costs = local_prices(field,s,t)
    floor = min(costs)
    result = tuple(i for i,e in enumerate(costs) if e==floor)
    assert (floor,len(result)) == edge_minima(field)[2*s+t]
    return result


class OrdinarySpinLaw:
    def __init__(self, graph, nodes, ends, offsets, field, q):
        self.n,self.N = len(graph),len(nodes)
        self.nodes,self.offsets,self.field,self.q = nodes,offsets,field,Fraction(q)
        self.ends = ends
        self.edges = []
        self.local = []
        for i,(u,v) in enumerate(ends):
            start = self.n+12*i
            self.edges.extend(((u,start),(v,start+1)))
            self.edges.extend((start+a,start+b) for a,b in INTERNAL)
            self.local.append(edge_minima((field>>start)&4095))
        shore,uncut = self._reference_cut(graph)
        all_old = (1 << self.n)-1
        old_field = field&all_old
        # A lower bound on the perturbation relative to the clean objective.
        shift = -4*old_field.bit_count()
        clean = edge_minima(0)
        for table in self.local:
            shift += min(table[i][0]-clean[i][0] for i in range(4))
        trial = {shore,all_old^shore,shore|old_field,(all_old^shore)|old_field}
        upper = min(self.old_price(x)[0] for x in trial)
        self.deficit = upper+5*len(ends)+self.n//2-shift
        if self.deficit < 0 or self.deficit > 4*field.bit_count()+uncut//2:
            raise ArithmeticError("inconsistent clean-deficit bounds")
        self._prepare_ground(graph,shore,upper)

    def _reference_cut(self,graph):
        colors = nx.bipartite.color(graph)
        return sum(1 << v for v,c in colors.items() if c),0

    def _prepare_ground(self,graph,shore,upper):
        all_old = (1 << self.n)-1
        tree = list(nx.bfs_edges(graph,0))
        # Changing a tree edge's target complements exactly its descendant subtree.
        descendants = [1<<i for i in range(self.n)]
        for u,v in reversed(tree):
            descendants[u] |= descendants[v]
        flips = [descendants[v] for _,v in tree]
        self.floor,self.ground = upper,[]
        self.examined = 0
        for size in range(min(len(flips),3*self.deficit)+1):
            for selected in combinations(flips,size):
                x = shore
                for mask in selected:
                    x ^= mask
                for old in (x,all_old^x):
                    self.examined += 1
                    e,ways = self.old_price(old)
                    if e < self.floor:
                        self.floor,self.ground = e,[]
                    if e == self.floor:
                        self.ground.append((old,ways))
        self.g = sum(m for _,m in self.ground)
        if not self.g:
            raise ArithmeticError("no minimizing original word was enumerated")

    def old_price(self,x):
        e,ways = -x.bit_count()-4*(x&self.field).bit_count(),1
        for (u,v),table in zip(self.ends,self.local,strict=True):
            local,count = table[2*((x>>u)&1)+((x>>v)&1)]
            e += local
            ways *= count
        return e,ways

    def energy(self,x):
        return -x.bit_count()-4*(x&self.field).bit_count()+2*pairs_selected(x,self.edges)

    def ground_word(self,rng):
        index = rng.randrange(self.g)
        for old,weight in self.ground:
            if index < weight:
                break
            index -= weight
        return self._fill_interiors(old,rng)

    def _fill_interiors(self,old,rng):
        word = old
        for i,(u,v) in enumerate(self.ends):
            start = self.n+12*i
            options = minimizing_interiors((self.field>>start)&4095,(old>>u)&1,(old>>v)&1)
            word |= rng.choice(options) << start
        return word

    @property
    def ground_envelope(self):
        return self.g

    def try_ground(self,rng):
        return self.ground_word(rng)

    def logical_draw(self,rng):
        a,b = self.q.numerator,self.q.denominator
        ground = self.ground_envelope*b
        total = ground+(1<<self.N)*a
        while True:
            if rng.randrange(total) < ground:
                proposal = self.try_ground(rng)
                if proposal is not None:
                    return proposal
                continue
            x = rng.getrandbits(self.N)
            gap = self.energy(x)-self.floor
            if gap < 0:
                raise ArithmeticError("a sampled energy falls below the computed minimum")
            if gap and rng.randrange(b**(gap-1)) < a**(gap-1):
                return x

    def parities(self,word):
        return {v:((word>>i)&1)^self.offsets[v] for i,v in enumerate(self.nodes)}

    def draw(self,rng):
        return self.parities(self.logical_draw(rng))

    def relative_mass(self,epsilon):
        """Relative approximation to the logical partition after removing q^floor."""
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1:
            raise ValueError("relative precision must be between zero and one")
        if (1<<self.N)*self.q <= epsilon*self.g:
            return Fraction(self.g)
        # Contract each disjoint twelve-site interior before the final exact sum.
        # At the registered repetition this branch has 2^N <= 1/epsilon.
        tables = []
        for i in range(len(self.ends)):
            field = (self.field >> (self.n+12*i))&4095
            entries = []
            for s,t in ((0,0),(0,1),(1,0),(1,1)):
                hist = Counter(local_prices(field,s,t))
                entries.append(sum(m*self.q**e for e,m in hist.items()))
            tables.append(entries)
        mass = Fraction()
        for old in range(1 << self.n):
            weight = self.q**(-old.bit_count()-4*(old&self.field).bit_count()-self.floor)
            for (u,v),table in zip(self.ends,tables,strict=True):
                weight *= table[2*((old>>u)&1)+((old>>v)&1)]
            mass += weight
        return mass


class FewFieldReference(BufferedBundleWords):
    """Condition directly on the retained named signed rows and the supplied pinned word."""
    spin_law = OrdinarySpinLaw
    require_bipartite = True

    def __init__(self,fibers,frame,weight):
        super().__init__(fibers,frame,weight)
        if any(b.bit_count()!=30 for b in self.bundles) or sum(self.bundles)!=(1<<self.sites)-1:
            raise ValueError("the received names must split into complete thirty-site bundles")
        graph = nx.Graph()
        counts = Counter(self.signed_scopes)
        for (pair,h),m in counts.items():
            if len(pair)!=2 or graph.has_edge(*pair):
                raise ValueError("each signed pair must have a single target")
            graph.add_edge(*pair,sign=h,count=m)
        free = set(self.pivots)
        if self.pinned != sum(self.bundles[v] for v in self.absolute):
            raise ValueError("a logical or pinned triangle bundle is only partially free")
        logical = graph.subgraph(free)
        old,nodes,ends = acquire_ornaments(logical,require_bipartite=self.require_bipartite)
        repetitions = {d['count'] for _,_,d in logical.edges(data=True)}
        if len(repetitions)!=1:
            raise ValueError("the free cubic edges must have one common repetition")
        self.repeats, = repetitions
        expected = {tuple(sorted(e)):(1,self.repeats) for e in logical.edges()}
        private = {}
        self.triangles = {}
        used_triangles = set()
        for v in nodes:
            p, = set(graph[v])-free
            c,d = sorted(set(graph[p])-{v})
            triangle = {p,c,d}
            if len(triangle)!=3 or not triangle.isdisjoint(free|used_triangles):
                raise ValueError("the pinned private triangles must be disjoint")
            used_triangles.update(triangle)
            private[v] = p
            self.triangles[v] = (p,c,d)
            for a,b,t,m in ((v,p,0,2*self.repeats),(p,c,0,1),(p,d,0,1),(c,d,1,1)):
                key = tuple(sorted((a,b)))
                if key in expected:
                    raise ValueError("two private attachments share a printed edge")
                expected[key] = t,m
        if len(expected)!=graph.number_of_edges() or used_triangles!=set(self.absolute):
            raise ValueError("the public private-triangle inventory is incomplete")
        gauge = {nodes[0]:0}
        for a,b in nx.bfs_edges(graph,nodes[0]):
            target,_ = expected[tuple(sorted((a,b)))]
            gauge[b] = gauge[a]^graph[a][b]['sign']^target
        if any(graph[a][b]['count']!=m or graph[a][b]['sign']^gauge[a]^gauge[b]!=t
               for (a,b),(t,m) in expected.items()):
            raise ValueError("signed target or multiplicity contradicts the recovered gauge")
        self.base_gauge = gauge.copy()
        field = sum((self.absolute[private[v]]^gauge[private[v]])<<i for i,v in enumerate(nodes))
        if 2*field.bit_count()>len(nodes):
            gauge = {v:g^1 for v,g in gauge.items()}
            field ^= (1<<len(nodes))-1
        self.old,self.nodes,self.ends = old,nodes,ends
        self.gauge,self.field = gauge,field
        self.fixed_losses = sum(m*(self.absolute[a]^self.absolute[b]^h)
                                for ((a,b),h),m in counts.items() if a not in free and b not in free)
        self.loss_shift = self.fixed_losses+self.repeats*(logical.number_of_edges()+2*field.bit_count())

    @cached_property
    def spins(self):
        return self.spin_law(self.old,self.nodes,self.ends,self.gauge,self.field,self.weight**self.repeats)

    def balanced_frame(self,eta,rng,*,orientation=0):
        """Sample the named balanced-frame prior relative to either observed global gauge."""
        eta = Fraction(eta)
        if not 0<=eta<=1 or orientation not in (0,1):
            raise ValueError("invalid error probability or gauge orientation")
        frame = rng.getrandbits(self.sites)&self.pinned
        errors = 0
        for v in self.nodes:
            bit = int(rng.randrange(eta.denominator)<eta.numerator)
            errors += bit
            for pin in self.triangles[v]:
                mask = self.bundles[pin]
                if ((frame&mask).bit_count()&1) != bit^orientation^self.base_gauge[pin]:
                    frame ^= mask&-mask
        return frame,errors

    @property
    def partition(self):
        raise ValueError("supply a requested relative precision to relative_partition")

    def relative_partition(self,epsilon):
        exponent = self.loss_shift+self.repeats*self.spins.floor
        return ((1 << (29*self.spins.N))*self.weight**exponent*
                self.spins.relative_mass(epsilon))

    def draw_ground(self,rng):
        return self.lift(self.spins.parities(self.spins.ground_word(rng)),rng)


class NumberedFewFieldSAT:
    """Use original clauses or their signed native parse. Infer center count from the site inventory."""
    reference = FewFieldReference

    def __init__(self,printed):
        self.native = printed if isinstance(printed, LastCellNativeWords) else LastCellNativeWords(printed)
        sites = len(self.native.sites)
        count,remainder = divmod(sites,120)
        if remainder or not count:
            raise ValueError("incomplete logical and private bundle inventory")
        self.fibers = BufferedSitePrograms(self.native.restriction(range(len(self.native.rows))),sites,count)

    def condition(self,frame,weight=grid_weight(COLD_CELL)):
        return self.reference(self.fibers,frame,weight)

    def read_pins(self,physical):
        """Translate observed named pin values through the actual printed signed permutation."""
        frame = 0
        for i,v in enumerate(self.native.sites):
            if (self.fibers.pinned >> i)&1:
                name = self.native.mapping[v]
                value = physical[abs(name)]
                if value not in (0,1):
                    raise ValueError("each observed pin must have a Boolean value")
                frame |= (1^value^int(name<0)) << i
        return frame

    def draw(self,physical,rng):
        law = self.condition(self.read_pins(physical))
        return self.native.complete(law.draw(rng))

    def draw_independent_frame(self,eta,rng,*,orientation=0,max_errors=None):
        if max_errors is not None and (type(max_errors) is not int or max_errors<0):
            raise ValueError("the error cutoff must be a nonnegative integer")
        frame,errors = self.condition(0).balanced_frame(eta,rng,orientation=orientation)
        if max_errors is not None and errors>max_errors:
            named = frame|(rng.getrandbits(self.fibers.sites)&~self.fibers.pinned)
        else:
            named = self.condition(frame).draw(rng)
        return frame,self.native.complete(named)
