"""Read, price and complete unpinned three-occurrence ordinary sources at the native activity."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product
from math import prod
from random import SystemRandom

from counting_cubic_fano_port_words import CountedPortProposal, PortDeletion
from evidence_on_private_leaf_bonds import BITS, COLD, signed_table, thermal_table
from fano_ternary_component_decoder import weighted_heads
from native_heat_bath_with_unbounded_source_degree import bernoulli
from recovering_signed_five_row_paths import recover_printed_junctions
from winding_at_signed_five_row_junctions import complete_source_word, exact_choice
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def validate_source(clauses):
    if not clauses or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in clauses):
        raise ValueError("expected proper nonempty ordinary source triples")
    degree = Counter(abs(a) for row in clauses for a in row)
    if max(degree.values()) > 3:
        raise ValueError("the source permits at most three occurrences per site")
    return degree


def hall_perfect_word(clauses, decorated=False):
    """Return all named and private bits of a perfect original print, from just the signed rows."""
    clauses = tuple(tuple(row) for row in clauses)
    names = sorted(validate_source(clauses))
    incidence = [[(abs(a), int(a<0)) for a in row] for row in clauses]
    owners = weighted_heads(incidence, [1]*len(clauses))
    if len(owners) != len(clauses):
        raise ArithmeticError("the degree-three Hall certificate lost a clause owner")
    raw = dict.fromkeys(names,0)
    for v, i in owners.items():
        raw[v] = int(v in clauses[i])
    index = {v:i+1 for i,v in enumerate(names)}
    dense = tuple(tuple(index[abs(a)]*(1 if a>0 else -1) for a in row) for row in clauses)
    packed = sum(raw[v] << (i-1) for v,i in index.items())
    out = lift_word(dense, packed, decorated, 0, False)
    first_private = max(names)+1
    for j in range(1+(13 if decorated else 10)*len(clauses)):
        raw[first_private+j] = (out >> (len(names)+j)) & 1
    return raw


def printed_word(printed, *, sample=False, rng=None):
    """Recover the actual physical names and return a perfect witness or a pendant-law draw."""
    source, decorated, mapping = recover_printed_junctions(printed)
    if sample:
        canonical = PendantNetwork(source,decorated).sample(rng)
    else:
        canonical = hall_perfect_word(source,decorated)
    return {abs(name):canonical[v] ^ (name<0) for v,name in mapping.items()}


def truth_odds_factor(h, x, y):
    return (h[0]+(x+y)*h[1]+x*y*h[2])/(h[1]+(x+y)*h[2]+x*y*h[3])


def cheapest_trees(h, limit):
    """Minimum root odds at each exact clause size. Keep a tree attaining each minimum."""
    messages, arms = [F(1)], [F(1)]
    trees, children = [()], [None]
    for size in range(1,limit+1):
        value, i = min((truth_odds_factor(h, messages[j], messages[size-1-j]), j)
                       for j in range((size-1)//2+1))
        arms.append(value)
        children.append((trees[i],trees[size-1-i]))
        value, i = min((arms[j]*arms[size-j],j) for j in range(size//2+1))
        messages.append(value)
        trees.append(tuple(children[j] for j in (i,size-i) if j))
    return messages, trees


def effective(h, odds):
    return tuple(h[j]+odds*h[j+1] for j in range(3))


def uniqueness_sign(bond):
    """Negative means two distinct positive cavity messages form a two-cycle."""
    a,b,c = bond
    return 3*a*a*c*c + 4*a*a*b*c + 6*a*b*b*c + 4*a*b*c*c - b**4


def pendant_rows(edges, matching, tree):
    """Build the homogeneous ordinary source. Each arm uses two new children."""
    last = max(max(edge) for edge in edges)
    matching = {frozenset(e) for e in matching}
    rows = []
    for v,w in edges:
        last += 1
        sign = 1 if frozenset((v,w)) in matching else -1
        rows.append((sign*v,sign*w,last))
        todo = [(last,tree)]
        while todo:
            parent,shape = todo.pop()
            for a,b in shape:
                u,w = last+1,last+2
                last += 2
                rows.append((-parent,u,w))
                todo.extend(((u,a),(w,b)))
    return tuple(rows)


def incidence_core(clauses):
    """Variables are positive nodes; a negative node represents an ordinary clause."""
    neighbors = defaultdict(set)
    for i,row in enumerate(clauses,1):
        for v in map(abs,row):
            neighbors[v].add(-i)
            neighbors[-i].add(v)
    graph = {v:set(ns) for v,ns in neighbors.items()}
    queue = deque(v for v,ns in graph.items() if len(ns) <= 1)
    while queue:
        v = queue.popleft()
        for w in graph.pop(v, ()):
            graph[w].remove(v)
            if len(graph[w]) == 1:
                queue.append(w)
    return graph, neighbors


class PendantNetwork:
    """Recognize the cubic core and signed trees after arbitrary source renaming and switching."""

    def __init__(self, clauses, decorated=False, t=COLD):
        self.clauses = tuple(tuple(row) for row in clauses)
        validate_source(self.clauses)
        self.decorated, self.t = decorated, F(t)
        if not 0 < self.t < 1:
            raise ValueError("expected activity strictly between zero and one")
        self.h = thermal_table(decorated,self.t)
        core, incidence = incidence_core(self.clauses)
        self.ports = tuple(sorted(v for v in core if v>0))
        if not self.ports or any(len(core[v]) != 3 for v in self.ports):
            raise ValueError("expected a cubic incidence core")
        self.flip = {}
        main = []
        for key, ends in core.items():
            if key>0:
                continue
            if len(ends) != 2:
                raise ValueError("a surviving clause needs exactly two core variables")
            row = self.clauses[-key-1]
            leaf = next(a for a in row if abs(a) not in ends)
            u,v = (a for a in row if a != leaf)
            if abs(leaf) in self.flip:
                raise ValueError("two core edges cannot share a pendant root")
            self.flip[abs(leaf)] = int(leaf<0)
            main.append((u,v,abs(leaf),key))
        self.matched = True
        for v in self.ports:
            positive = sum(v in self.clauses[-k-1] for k in core[v])
            if positive not in (1,2):
                self.matched = False
            self.flip[v] = int(positive==2)
        self.children = {}
        self.order = []
        queue = deque((root,key) for _,_,root,key in main)
        while queue:
            site,parent = queue.popleft()
            self.order.append(site)
            self.children[site] = []
            for key in incidence[site] - {parent}:
                row = self.clauses[-key-1]
                local = next(a for a in row if abs(a)==site)
                sign = (local<0) ^ self.flip[site]
                a,b = (v for v in row if abs(v)!=site)
                for child in (a,b):
                    if abs(child) in self.flip:
                        raise ValueError("the off-core occurrences must form disjoint trees")
                    self.flip[abs(child)] = int(child<0)
                    queue.append((abs(child),key))
                self.children[site].append((sign,abs(a),abs(b)))
        if set(self.flip) != {v for v in incidence if v>0}:
            raise ValueError("expected every site to belong to the cubic core or a pendant tree")
        self.message = {}
        for site in reversed(self.order):
            self.message[site] = tuple(prod((sum(self.arm_weights(arm,bit))
                                             for arm in self.children[site]), start=F(1))
                                       for bit in BITS)
        self.core_edges = []
        self.fields = {v:(F(1),F(1)) for v in self.ports}
        self.neighbors = {v:{} for v in self.ports}
        self.pins = {}
        for left,right,root,_ in main:
            u,v = abs(left),abs(right)
            a,b = (left<0)^self.flip[u], (right<0)^self.flip[v]
            if a != b:
                self.matched = False
            if v in self.neighbors[u]:
                raise ValueError("expected a simple cubic core")
            lo,hi = self.message[root]
            bond = tuple(lo*self.h[j]+hi*self.h[j+1] for j in range(3))
            self.core_edges.append((u,v,root,(a,b),bond))
            normalized = tuple(value/bond[1] for value in bond)
            table = signed_table(normalized, -1 if a else 1, -1 if b else 1)
            self.neighbors[u][v] = table
            self.neighbors[v][u] = tuple(zip(*table))

    def arm_weights(self, arm, bit):
        sign,u,v = arm
        return tuple(self.h[(bit ^ sign)+a+b]*self.message[u][a]*self.message[v][b]
                     for a,b in product(BITS,repeat=2))

    def weight(self, core):
        if core.keys() != set(self.ports) or any(bit not in BITS for bit in core.values()):
            raise ValueError("expected one canonical bit per cubic site")
        factors = Counter((bond,(core[u]^a)+(core[v]^b))
                          for u,v,_,(a,b),bond in self.core_edges)
        return (1 << (len(self.clauses)+1))*prod(bond[j]**n for (bond,j),n in factors.items())

    def restore(self, core, rng):
        encoded = dict(core)
        for u,v,root,(a,b),_ in self.core_edges:
            j = (core[u]^a)+(core[v]^b)
            odds = self.h[j+1]*self.message[root][1]/(self.h[j]*self.message[root][0])
            encoded[root] = bernoulli(odds/(1+odds),rng)
        for v in self.order:
            for arm in self.children[v]:
                _,a,b = arm
                encoded[a],encoded[b] = exact_choice(tuple(product(BITS,repeat=2)),
                                                     self.arm_weights(arm,encoded[v]),rng)
        raw = {v:b^self.flip[v] for v,b in encoded.items()}
        return complete_source_word(self.clauses,self.decorated,self.t,raw,rng)

    def relative_partition(self, epsilon):
        return IntervalCore(self).partition(epsilon)

    def sample(self, rng=None):
        return IntervalCore(self).sample(SystemRandom() if rng is None else rng)


class IntervalCore(CountedPortProposal):
    """Use deterministic enclosures of deletion odds as the sequential rejection proposal."""

    def __init__(self, law):
        self.law = law
        self.initial = {v:a[1]/a[0] for v,a in law.fields.items()}
        self.used_depth = 0

    def depth(self, total_log_error):
        if total_log_error <= 0:
            raise ValueError("expected a positive log error")
        return F(total_log_error)/max(1,len(self.initial))

    def bounds(self, v, fields, depth):
        links = [(w,m) for w,m in self.law.neighbors[v].items() if w in fields]
        lo = hi = fields[v]
        if not depth:
            for _,m in links:
                ratios = [m[1][b]/m[0][b] for b in BITS]
                lo *= min(ratios)
                hi *= max(ratios)
            return lo,hi
        children = dict(fields)
        del children[v]
        for w,m in links:
            children[w] *= m[0][1]/m[0][0]
        for w,m in links:
            children[w] = fields[w]
            interval = self.bounds(w,children,depth-1)
            factors = [(m[1][0]+m[1][1]*x)/(m[0][0]+m[0][1]*x) for x in interval]
            lo *= min(factors)
            hi *= max(factors)
            children[w] *= m[1][1]/m[1][0]
        return lo,hi

    def word_probability(self, relative_odds_error, word=None, rng=None):
        fields, output, prob = dict(self.initial), {}, F(1)
        for v in self.law.ports:
            for depth in range(len(fields)+1):
                lo,hi = self.bounds(v,fields,depth)
                if hi <= (1+relative_odds_error)*lo:
                    break
            self.used_depth = max(depth,self.used_depth)
            one = lo/(1+lo)
            bit = bernoulli(one,rng) if word is None else word[v]
            output[v] = bit
            prob *= one if bit else 1-one
            PortDeletion.pin(self,v,bit,fields)
        return output,prob
