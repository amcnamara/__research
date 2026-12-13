"""A unique three-way Boolean copy using only repeated-pair and distinct nominations.

A network is an ordered list of node types, a pairing of (node,port) slots,
and an ordered boundary. Type 3 is exact one. Type k<3 singles out port k
and ties the other two. Mode i is a mask of active ports.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product

import networkx as nx

from exchanged_latin_blocks_at_the_prism_marker import exchange,ordered_program,Split
from linear_positive_triples_on_a_programmable_prism import linear_marker

E = 3
MODES = tuple((0,1<<k,7^(1<<k)) for k in range(3))+((1,2,4),)


def bipartite(left,right,adj):
    """Number the ports on the right by left occurrence, the left in given order."""
    assert len(adj)==len(left)
    seen = Counter()
    links = []
    for i,row in enumerate(adj):
        for a,j in enumerate(row):
            links.append(((i,a),(len(left)+j,seen[j])))
            seen[j] += 1
    assert seen==Counter({j:3 for j in range(len(right))})
    return Network(left+right,tuple(links),tuple((i,2) for i in range(3)))


@dataclass(frozen=True)
class Network:
    types: tuple
    links: tuple
    ends: tuple

    def graph(self):
        g = nx.Graph()
        g.add_nodes_from(range(len(self.types)))
        g.add_edges_from((u,v) for (u,a),(v,b) in self.links)
        slots = [s for uv in self.links for s in uv]+list(self.ends)
        assert len(set(slots))==len(slots) and set(slots)==set(product(g,range(3)))
        assert g.size()==len(self.links) and not nx.number_of_selfloops(g)
        assert nx.is_bipartite(g) and nx.is_connected(g)
        return g

    def states(self):
        """Enumerate every extension, pruning only on an already closed wire."""
        g = self.graph()
        checked = {v:[] for v in g}
        for (u,a),(v,b) in self.links:
            if u>v:
                u,v,a,b = v,u,b,a
            checked[v].append((u,a,b))

        def walk(w):
            v = len(w)
            if v==len(g):
                yield tuple(w[i]>>j&1 for i,j in self.ends),w
                return
            for m in MODES[self.types[v]]:
                if all((w[u]>>a&1)==(m>>b&1) for u,a,b in checked[v]):
                    yield from walk(w+(m,))
        yield from walk(())

    def offset(self,k):
        def add(p):
            return p[0]+k,p[1]
        return tuple((add(x),add(y)) for x,y in self.links),tuple(map(add,self.ends))

    def emit(self,default):
        """Name the default rotation zero at each cell. The remaining rotations are free to order."""
        self.graph()
        assert not self.ends and len(default)==len(self.types)
        wires = {}
        for p,q in self.links:
            wires[p],wires[q] = q,p
        tags,labels = [],[]
        for i,t in enumerate(self.types):
            masks = (default[i],)+tuple(m for m in MODES[t] if m!=default[i])
            assert len(masks)==3
            tags.append(tuple(next(j for j,m in enumerate(masks) if m>>k&1) for k in range(3)))
            labels.append({m:tuple(9*i+3*u+(u+j)%3 for u in range(3)) for j,m in enumerate(masks)})
        assert all(len(set(row)) in (2,3) for row in tags)
        return exchange(wires,tags),tuple(labels)


GRID = ((0,1),(1,2),(2,3),(0,2,3),(0,1,3))
ZERO = bipartite((1,2,2,1,1),(0,2,2,E),GRID)


def equality():
    """E_i(x_i,p_i,q_i), T_i(x_i,x_i,p_(i-1)), with all q pinned to zero."""
    gate,ends = ZERO.offset(6)
    links = []
    for i in range(3):
        links.extend([((i,0),(3+i,0)),((i,1),(3+(i+1)%3,2)),((i,2),ends[i])])
    return Network((E,)*3+(2,)*3+ZERO.types,tuple(links)+gate,tuple((3+i,1) for i in range(3)))


COPY = equality()
CHOICE = {a[0]:row for a,row in COPY.states()}


def selected(labels,states):
    return {v for m,rows in zip(states,labels,strict=True) for v in rows[m]}


def bitset(s):
    return sum(1<<x for x in s)


def split(triples,labels,modes,inverted=False):
    default = selected(labels,modes)
    result = ordered_program(triples,1,default)
    if inverted:
        result = Split(result.rows,inverted=True,by_color=True)
    assert result.lift(bitset(default))==result.program.default and result.program.advances(3)
    return result


class MixedGuard:
    """Substitute the simple bipartite copy at every guarded three-use variable."""
    def __init__(self,variables,cnf,padding,*,pad_to=None):
        self.source = linear_marker(variables,cnf,padding,pad_to=pad_to)
        p = self.source.program
        old = p.circuit()
        self.m = m = old.variables
        active = {i for i in range(m) if p.default>>i&1}
        clauses = [sorted((x-1 for x in row),key=lambda x:(x not in active,x!=old.marker-1))
                   for row in old.clauses]
        k = next(i for i,row in enumerate(clauses) if old.marker-1 in row)
        clauses[0],clauses[k] = clauses[k],clauses[0]
        assert clauses[0][1]==old.marker-1
        self.rows = tuple(tuple(row) for row in clauses)
        terminals,links = [],[]
        for x in range(m):
            block,end = COPY.offset(m+15*x)
            terminals.append(end)
            links.extend(block)
        used = Counter()
        for i,row in enumerate(clauses):
            for j,x in enumerate(row):
                links.append(((i,j),terminals[x][used[x]]))
                used[x]+=1
        assert set(used.values())=={3} and len(used)==m
        self.network = Network((E,)*m+COPY.types*m,tuple(links),())
        default = self.modes(active)
        self.triples,self.labels = self.network.emit(default)
        self.physical = split(self.triples,self.labels,default)
        self.marker = old.marker-1

    def modes(self,active):
        def mask(row):
            i, = (i for i,x in enumerate(row) if x in active)
            return 1<<i
        return tuple(map(mask,self.rows))+tuple(t for x in range(self.m) for t in CHOICE[int(x in active)])

    def lift(self,active):
        modes = self.modes(active)
        labels = selected(self.labels,modes)
        assert len(labels)==len(self.triples)//3
        assert all(len({self.triples[x][j] for x in labels})==len(labels) for j in range(3))
        x = bitset(labels)
        return x,self.physical.lift(x)

    def decode(self,word):
        labels = self.physical.decode(word)
        read = set()
        for i in range(self.m):
            terminal = self.labels[self.m+15*i+3]
            occupied = all(labels>>x&1 for x in terminal[3])
            if occupied:
                read.add(i)
        if self.lift(read)!=(labels,word):
            raise ValueError("inconsistent closed copy or positive row")
        return self.source.decode(bitset(read))


def probe(enabled):
    """One changed nomination at the same default on a simple cubic bipartite host."""
    cap = bipartite((0,2,E,1,2),((2 if enabled else E),E,1,2),GRID)
    links,ends = cap.offset(15)
    return Network(COPY.types+cap.types,COPY.links+links+tuple(zip(COPY.ends,ends)),())


def delay():
    """A bipartite K3,3 with the last edge open."""
    pairs = tuple(((i,j),(3+j,i)) for i,j in product(range(3),repeat=2) if (i,j)!=(2,2))
    return Network((E,)*6,pairs,((2,2),(5,2)))


DELAY = delay()
DELAY_STATES = {k:tuple(w for (p,q),w in DELAY.states() if p==q==k) for k in (0,1)}


def extend(net,lengths):
    """Leave original port labels fixed. Connect by this many disjoint missing-edge blocks."""
    lengths = tuple(lengths)
    if net.ends or len(lengths)!=len(net.links) or any(j<0 for j in lengths):
        raise ValueError("expected a closed network and nonnegative lengths")
    n = len(net.types)
    links = []
    for (p,q),length in zip(net.links,lengths):
        for _ in range(length):
            edges,(left,right) = DELAY.offset(n)
            links.extend(edges)
            links.append((p,left))
            p = right
            n += 6
        links.append((p,q))
    grown = Network(net.types+(E,)*(n-len(net.types)),tuple(links),())

    def lift(w,rank=0):
        result = list(w)
        for ((u,i),(v,j)),length in zip(net.links,lengths):
            k = w[u]>>i&1
            if k!=(w[v]>>j&1):
                raise ValueError("unequal contact")
            for _ in range(length):
                rank,offset = divmod(rank,len(DELAY_STATES[k]))
                result.extend(DELAY_STATES[k][offset])
        if rank:
            raise ValueError("rank out of range")
        return tuple(result)

    def bits(w):
        return sum((2-(w[u]>>i&1))*t for ((u,i),_),t in zip(net.links,lengths))
    return grown,lift,bits
