"""Recover signed exact-one ports, sample their matching, and lift to the measured numbered SAT word."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import lcm, prod

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import signed_components
from conditioned_cyclic_planar_sat_spin_words import edge_options
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from weighted_permanent_for_measured_prism_ports import annealed_permanent


class EmptyShore(ValueError):
    """An actual contradiction or absent perfect matching proves this shore has no old grounds."""


def rational_index(weights, rng):
    weights = tuple(map(Fraction, weights))
    unit = lcm(*(w.denominator for w in weights))
    return draw_index([int(unit*w) for w in weights], rng)


def exact_permanent(matrix):
    """Exact nonnegative integer permanent for the finite comparator."""
    @cache
    def count(remaining):
        if not remaining:
            return 1
        row = matrix[len(matrix)-remaining.bit_count()]
        total = 0
        for j, weight in enumerate(row):
            if weight and remaining & (1 << j):
                total += weight * count(remaining ^ (1 << j))
        return total
    return count((1 << len(matrix))-1)


def has_matching(matrix):
    if not matrix:
        return True
    n = len(matrix)
    graph = nx.Graph()
    graph.add_nodes_from(range(2*n))
    graph.add_edges_from((i,n+j) for i,row in enumerate(matrix) for j,w in enumerate(row) if w)
    return len(nx.bipartite.maximum_matching(graph,top_nodes=range(n))) == 2*n


class CountPermanent:
    """Count supported minors. The optional FPRAS accepts integer weights, accuracy, failure and RNG."""

    def __init__(self, backend, size, epsilon, rng):
        self.backend, self.rng = backend, rng
        self.relative = epsilon / (64*(size+1))
        self.failure = epsilon / (64*(size+1)**2)
        self.memo = {}

    def __call__(self, matrix):
        if matrix not in self.memo:
            if not matrix:
                answer = 1
            elif not has_matching(matrix):
                answer = 0
            elif self.backend is None and len(matrix)<=16:
                answer = exact_permanent(matrix)
            else:
                estimate = self.backend or annealed_permanent
                answer = Fraction(estimate(matrix,self.relative,self.failure,self.rng))
                # The exact positive integral permanent is between these two endpoints.
                answer = min(prod(map(sum,matrix)),max(1,answer))
            self.memo[matrix] = answer
        return self.memo[matrix]


@dataclass
class FillTable:
    roots: tuple
    words: dict


def indicator_columns(law, old, logical):
    """Read every nonconstant literal across the three physical fillings as a signed state indicator."""
    fills = [edge_options(0,old>>u&1,old>>v&1,(0,)*12)[1][0] for u,v in law.ends]
    if any(len(options)!=3 for options in fills):
        raise ValueError("each old edge needs three mixed-end original ground words")
    columns = defaultdict(int)
    target = 0
    for i,(_,mask,rhs) in enumerate(logical):
        rhs ^= (old & mask).bit_count() % 2
        interior = mask >> law.n
        while interior:
            bit = interior & -interior
            edge,position = divmod(bit.bit_length()-1,12)
            digits = tuple(word>>position&1 for word in fills[edge])
            majority = int(sum(digits)>=2)
            rhs ^= majority
            if 0 < sum(digits) < 3:
                state = digits.index(1-majority)
                columns[edge,state] ^= 1 << i
            interior ^= bit
        target |= rhs << i
    tokens = sorted(t for t in columns if columns[t])
    return fills, tokens, [columns[t] for t in tokens], target


def grouped_tables(fills, tokens, groups):
    """Retain the literal fillings of every compatible tuple of grouped indicators."""
    by_edge = [[] for _ in fills]
    root_count = 0
    for free,entries in groups:
        root = root_count if free else None
        root_count += int(free)
        for j,offset in entries:
            edge,state = tokens[j]
            by_edge[edge].append((state,root,offset))
    tables = []
    for options,ports in zip(fills,by_edge,strict=True):
        roots = tuple(sorted({r for _,r,_ in ports if r is not None}))
        words = defaultdict(list)
        for at,word in enumerate(options):
            values = {None:0}
            for state,root,offset in ports:
                value = int(state==at)^offset
                if values.setdefault(root,value) != value:
                    break
            else:
                words[tuple(values[r] for r in roots)].append(word)
        tables.append(FillTable(roots,dict(words)))
    return root_count,tables


def port_tables(law, old, logical):
    fills, tokens, columns, target = indicator_columns(law, old, logical)
    try:
        groups = signed_components(columns, target)
    except ValueError as error:
        if str(error)=="inconsistent feature parities":
            raise EmptyShore("the signed port equations contradict this shore") from error
        raise
    return grouped_tables(fills, tokens, groups)


def remove_forced(tables):
    """Propagate every locally constant phase before recognizing the remaining services."""
    fixed = {}
    while True:
        found = {}
        reduced = []
        for table in tables:
            keep = tuple(i for i,r in enumerate(table.roots) if r not in fixed)
            rows = {tuple(key[i] for i in keep):words for key,words in table.words.items()
                    if all(fixed.get(r,d)==d for r,d in zip(table.roots,key,strict=True))}
            if not rows:
                raise EmptyShore("a received edge has no compatible original ground word")
            roots = tuple(table.roots[i] for i in keep)
            for i,r in enumerate(roots):
                digits = {key[i] for key in rows}
                if len(digits)==1:
                    bit = digits.pop()
                    if found.setdefault(r,bit)!=bit:
                        raise EmptyShore("two original edges force opposite port values")
            reduced.append(FillTable(roots,rows))
        tables = reduced
        if not found:
            return fixed,tables
        fixed.update(found)


def service_centers(tables):
    centers,incidence = {},defaultdict(list)
    for j,table in enumerate(tables):
        d = len(table.roots)
        if d < 2:
            continue
        if d not in (2,3):
            raise ValueError("expected an exact-one row of two or three ports")
        choices = [base for base in product((0,1),repeat=d)
                   if {tuple(b^int(h==i) for h,b in enumerate(base)) for i in range(d)}
                   == set(table.words)]
        if not choices:
            raise ValueError("the observed table is not a signed exact-one row")
        centers[j] = choices
        for i,r in enumerate(table.roots):
            incidence[r].append((j,i))
    constraints = defaultdict(list)
    anchor = -1
    for j,choices in centers.items():
        if len(choices)==1:
            constraints[anchor].append((j,0))
            constraints[j].append((anchor,0))
    for ends in incidence.values():
        if len(ends)!=2:
            raise ValueError("a nonconstant service port needs two distinct incident rows")
        (u,i),(v,j) = ends
        offset = centers[u][0][i] ^ centers[v][0][j]
        constraints[u].append((v,offset))
        constraints[v].append((u,offset))
    flips = {}
    for start in (anchor,*centers):
        if start in flips:
            continue
        flips[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v,offset in constraints[u]:
                bit = flips[u]^offset
                if v not in flips:
                    flips[v] = bit
                    stack.append(v)
                elif flips[v]!=bit:
                    raise ValueError("the two incidences disagree on the meaning of an occupied port")
    return {j:tuple(x^flips[j] for x in choices[0]) for j,choices in centers.items()},incidence


class MatchComponent:
    def __init__(self, graph, edges):
        color = nx.bipartite.color(graph)
        self.left = sorted(v for v in graph if color[v])
        self.right = sorted(v for v in graph if not color[v])
        if len(self.left)!=len(self.right):
            raise EmptyShore("the recovered row component has unequal shore sizes")
        self.ports = defaultdict(list)
        for u,v,r,weight in edges:
            if not color[u]:
                u,v = v,u
            self.ports[u,v].append((r,weight))
        rows = []
        self.scale = 1
        for u in self.left:
            masses = [sum(w for _,w in self.ports[u,v]) for v in self.right]
            unit = lcm(*(w.denominator for w in masses))
            self.scale *= unit
            rows.append(tuple(int(w*unit) for w in masses))
        self.matrix = tuple(rows)
        if not has_matching(self.matrix):
            raise EmptyShore("the positive port graph violates matching feasibility")

    def draw(self, count, rng):
        matrix,available = self.matrix,self.right[:]
        chosen = []
        for u in self.left:
            weights,minors = [],[]
            for j,w in enumerate(matrix[0]):
                minor = tuple(row[:j]+row[j+1:] for row in matrix[1:]) if w else ()
                weights.append(w*count(minor) if w else 0)
                minors.append(minor)
            j = rational_index(weights,rng)
            ports = self.ports[u,available.pop(j)]
            chosen.append(ports[rational_index([w for _,w in ports],rng)][0])
            matrix = minors[j]
        return chosen


class MatchingShore:
    def __init__(self, law, old, logical):
        self.old,self.n = old,law.n
        size,tables = port_tables(law,old,logical)
        fixed,self.tables = remove_forced(tables)
        unary = {r:[1,1] for r in range(size) if r not in fixed}
        centers,incidence = service_centers(self.tables)
        self.constant = Fraction(1)
        for table in self.tables:
            if not table.roots:
                self.constant *= len(table.words[()])
            elif len(table.roots)==1:
                row = unary[table.roots[0]]
                for bit in (0,1):
                    row[bit] *= len(table.words[(bit,)])
        self.independent = {r:w for r,w in unary.items() if r not in incidence}
        self.constant *= prod(map(sum,self.independent.values()))
        self.empty = {}
        self.graph = nx.MultiGraph()
        self.graph.add_nodes_from(centers)
        for r,ends in incidence.items():
            u,i = ends[0]
            v,_ = ends[1]
            bit = centers[u][i]
            self.empty[r] = bit
            self.constant *= unary[r][bit]
            w = Fraction(unary[r][1-bit],unary[r][bit])
            for row,pos in ends:
                assignment = tuple(b^int(j==pos) for j,b in enumerate(centers[row]))
                w *= len(self.tables[row].words[assignment])
            self.graph.add_edge(u,v,key=r,weight=w)
        if not nx.is_bipartite(self.graph):
            raise ValueError("the acquired row graph is nonbipartite")
        self.components = []
        for piece in nx.connected_components(self.graph):
            sub = self.graph.subgraph(piece)
            edges = list(sub.edges(keys=True,data="weight"))
            self.components.append(MatchComponent(sub,edges))

    def mass(self, count):
        return self.constant * prod(Fraction(count(c.matrix),c.scale) for c in self.components)

    def draw(self, count, rng):
        values = self.empty.copy()
        for r,weights in self.independent.items():
            values[r] = draw_index(weights,rng)
        for component in self.components:
            for r in component.draw(count,rng):
                values[r] ^= 1
        word = self.old
        for j,table in enumerate(self.tables):
            key = tuple(values[r] for r in table.roots)
            word |= rng.choice(table.words[key]) << (self.n+12*j)
        return word


class ReceivedMatchingReference:
    """Only signed clauses, actual named pins and parity observations describe the instance."""

    shore_type = MatchingShore

    def __init__(self, reader, pins, observations, *, weight=None):
        frame = reader.read_pins(pins)
        self.ref = reader.condition(frame) if weight is None else reader.condition(frame,weight)
        self.law = law = self.ref.spins
        if law.uncut or law.field:
            raise ValueError("expected homogeneous bipartite original ground shores")
        self.fiber = NamedParityFiber(reader.native,self.ref,observations)
        self.shores = []
        self.empty_reasons = []
        for old in (law.shore,law.shore^((1<<law.n)-1)):
            try:
                self.shores.append(self.shore_type(law,old,self.fiber.logical))
            except EmptyShore as error:
                self.empty_reasons.append(str(error))
        if not self.shores:
            raise EmptyShore("all original ground shores are excluded")

    def logical_draw(self, rng, *, epsilon=Fraction(1,100), permanent_fpras=None):
        epsilon = Fraction(epsilon)
        if not 0<epsilon<1:
            raise ValueError("expected total variation accuracy strictly between zero and one")
        count = CountPermanent(permanent_fpras,self.law.N,epsilon,rng)
        return self.choose_logical(rng, count)

    def choose_logical(self, rng, count):
        """Race the computed shore totals against the uniform positive-gap arm."""
        weights = tuple(shore.mass(count) for shore in self.shores)
        ground = max(1,min(self.fiber.logical_count,sum(weights)))
        q = self.law.q
        tail = self.fiber.logical_count*q
        while True:
            if rational_index((ground,tail),rng)==0:
                return self.shores[rational_index(weights,rng)].draw(count,rng)
            word = self.fiber.uniform_logical(rng)
            gap = self.law.energy(word)-self.law.floor
            if gap < 0:
                raise ArithmeticError("a compatible word fell below the original ground")
            if gap and rng.randrange(q.denominator**(gap-1)) < q.numerator**(gap-1):
                return word

    def draw(self, rng, **options):
        return self.fiber.lift(self.logical_draw(rng,**options),rng)


def draw_numbered_matching(printed, pins, observations, rng, **options):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedMatchingReference(reader,pins,observations)
    return reader.native.complete(model.draw(rng,**options))
