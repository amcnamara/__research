"""All tied left, all distinct right. Only singleton targets between row blocks change."""
from collections import defaultdict

import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import (
    E,Network,bipartite,selected,Split)
from linear_positive_triples_on_a_programmable_prism import linear_marker
from rotation_covers_for_exchanged_latin_prism_colors import recover


# The paired multigraph has a forced edge A--U leaving {A,B,C}.
# Its singleton terminal and the two exposed U stubs must be zero.
BRIDGE = bipartite((2,1,1,2,2,2,2),(E,)*6,
                   ((0,3),(3,5),(3,5),(0,1,4),(0,2,5),(1,2,4),(1,2,4)))
EXT = tuple(w for q,w in BRIDGE.states())
assert len(EXT)==12


def equality(zero=BRIDGE):
    inner,ports = zero.offset(6)
    links = []
    for i in range(3):
        links.extend([((i,0),(3+i,0)),((i,1),(3+(i+1)%3,2)),((i,2),ports[i])])
    return Network((E,)*3+(2,)*3+zero.types,tuple(links)+inner,tuple((3+i,1) for i in range(3)))


def cycles(rows):
    """Connect three occurrences of each variable in a directed cycle."""
    use = defaultdict(list)
    for k,row in enumerate(rows):
        if len(row)!=3:
            raise ValueError("three entries per row required")
        for j,x in enumerate(row):
            use[x].append(3*k+j)
    perm = [None]*(3*len(rows))
    for visits in use.values():
        if len(visits)!=3:
            raise ValueError("need exactly three occurrences")
        for i,j in zip(visits,visits[1:]+visits[:1]):
            perm[i] = j
    return tuple(perm)


class FixedPairs:
    """The two paired endpoints and all tags are fixed at each size.

    Slots 0,3,6,... give the default. Each x_i meets its fixed home row and
    the fixed E_i. Only the third contact from its T_i goes to E_{perm[i]}.
    """

    def __init__(self,rows,*,zero=BRIDGE,multiplicity=12,zero_lift=EXT.__getitem__):
        self.rows = tuple(map(tuple,rows))
        self.zero_lift,self.factor = zero_lift,multiplicity
        self.perm = cycles(self.rows)
        self.r = r = len(self.rows)
        self.default = {row[0] for row in self.rows}
        self.radix = multiplicity**r
        n = 3*r
        if any((i%3==0)!=(j%3==0) for i,j in enumerate(self.perm)):
            raise ValueError("the cyclic permutation changes the default bit")
        links = [((n+i,2),(j,1)) for i,j in enumerate(self.perm)]
        for i in range(n):
            links.extend([((n+i,0),(i,0)),((n+i,1),(2*n+i//3,i%3))])
        for i in range(r):
            internal,terminals = zero.offset(7*r+len(zero.types)*i)
            links.extend(internal)
            links.extend((x,(3*i+j,2)) for j,x in enumerate(terminals))
        self.net = Network((E,)*n+(2,)*n+(E,)*r+zero.types*r,tuple(links),())
        self.base = self.states(self.default)
        self.triples,self.labels = self.net.emit(self.base)

    def states(self,active,rank=0):
        if not 0<=rank<self.radix:
            raise ValueError("filling index out of range")
        bits = tuple(x in active for row in self.rows for x in row)
        if any(sum(bits[i:i+3])!=1 for i in range(0,len(bits),3)):
            raise ValueError("expected an exact-one assignment")
        answer = [1 if b else 2 for b in bits]+[3 if b else 4 for b in bits]
        answer.extend(1<<bits[i:i+3].index(True) for i in range(0,len(bits),3))
        for i in range(self.r):
            rank,digit = divmod(rank,self.factor)
            answer.extend(self.zero_lift(digit))
        return tuple(answer)

    def selection(self,active,rank=0):
        modes = self.states(active,rank)
        chosen = selected(self.labels,modes)
        assert len(chosen)==3*len(self.net.types)
        for i in range(3):
            assert len({self.triples[e][i] for e in chosen})==len(chosen)
        return chosen

    def program(self,slot,inverted=False):
        """Tap the event that the indicated input bit differs from its default."""
        label = 9*slot+1
        # Keep each numerical address in a fixed row. The selected rotation
        # is always the diagonal. Only column zero of color rows may change
        # on transposing two nondefault occurrence slots.
        out = []
        default = selected(self.labels,self.base)
        for k in range(3):
            rows = defaultdict(list)
            for i,t in enumerate(self.triples):
                rows[t[k]].append(i)
            keys = sorted(rows)
            if k==0:
                x = self.triples[label][0]
                keys.remove(x)
                keys.insert(0,x)
            for x in keys:
                group = sorted(rows[x],key=lambda i:(i not in default,i!=label,i))
                out.append(tuple(i+1 for i in group))
        assert out[0][1]==label+1
        return Split(out,inverted=inverted,by_color=True)

    def decode(self,chosen):
        """Project a labelled selection back onto positive variables."""
        if len(chosen)!=len(self.triples)//3 or any(
                len({self.triples[e][i] for e in chosen})!=len(chosen) for i in range(3)):
            raise ValueError("not an indexed three-way selection")
        bit = {}
        for j,x in enumerate(x for row in self.rows for x in row):
            taken = set(self.labels[j][1])<=chosen
            if taken!=bit.setdefault(x,taken):
                raise ValueError("inconsistent use")
        return {x for x in bit if bit[x]}


def guard(variables,cnf,padding,*,pad_to=None,**kwargs):
    first = linear_marker(variables,cnf,padding,pad_to=pad_to)
    p = first.program
    f = p.circuit()
    rows = [tuple(sorted((x-1 for x in row),key=lambda x:(1-(p.default>>x&1),x!=f.marker-1)))
            for row in f.clauses]
    i = next(i for i,row in enumerate(rows) if f.marker-1 in row)
    rows[0],rows[i] = rows[i],rows[0]
    assert rows[0][1]==f.marker-1
    return first,FixedPairs(rows,**kwargs)


def compact(enabled):
    """Three cycles of length three in either case, including the public true cycle."""
    rows = ((0,1,2),)*3 if enabled else ((0,1,1),(0,2,2),(0,1,2))
    return FixedPairs(rows)


class PairedGraph:
    """Recover the paired-edge graph and the target of each singleton from triples alone."""

    def __init__(self,triples,marker):
        self.cells,contacts = recover(triples)
        self.tied,self.vertices = {},{}
        self.pairs,self.single = {},{}
        for i,rows in enumerate(self.cells):
            typ = sorted(len(row.wires) for row in rows)
            if typ==[0,1,2]:
                self.tied[i] = {len(row.wires):row for row in rows}
            elif typ==[1,1,1]:
                self.vertices[i] = {next(iter(row.wires)):row for row in rows}
            else:
                raise ValueError("a constant nomination survived")
        host = nx.Graph(list(contacts.values()))
        if host.size()!=len(contacts) or not nx.is_connected(host):
            raise ValueError("expected connected simple contacts")
        self.endpoint = {}
        self.to_edge = {}
        for w,ends in contacts.items():
            left = [v for v in ends if v in self.tied]
            right = [v for v in ends if v in self.vertices]
            if len(left)!=1 or len(right)!=1:
                raise ValueError("expected one tied cell on every contact")
            self.to_edge[w],self.endpoint[w] = left[0],right[0]
        self.graph = nx.MultiGraph()
        self.graph.add_nodes_from(self.vertices)
        self.incoming = defaultdict(list)
        for i,words in self.tied.items():
            self.pairs[i] = u,v = tuple(self.endpoint[w] for w in words[2].wires)
            self.graph.add_edge(u,v,key=i)
            self.single[i] = x = self.endpoint[next(iter(words[1].wires))]
            self.incoming[x].append(i)
        (cell,choice), = ((i,row) for i,rows in enumerate(self.cells) for row in rows if marker in row.labels)
        # Translate a mark on either shore to an event on one tied cell.
        if cell in self.tied:
            self.mark = cell,len(choice.wires)
        else:
            w, = choice.wires
            i = self.to_edge[w]
            self.mark = i,1 if self.single[i]==cell else 2

    def weight(self,matching):
        """Return the two marked masses for a fixed matching of labelled pairs."""
        covered = {v for i in matching for v in self.pairs[i]}
        if len(covered)!=2*len(matching):
            raise ValueError("overlapping pairs")
        mass = options = 1
        mark,k = self.mark
        alive = mark not in matching and self.single[mark] not in covered
        for v in self.vertices.keys()-covered:
            n = sum(i not in matching for i in self.incoming[v])
            mass *= n
            if self.single[mark]==v:
                options = n
        paired = mass*int(mark in matching)
        single = mass//options if alive and mass else 0
        selected = (mass-single-paired,single,paired)[k]
        return mass-selected,selected

    def candidates(self):
        """Cover all vertices with no incoming singletons, ignoring which other services remain."""
        incident = {v:[k for _,_,k in self.graph.edges(v,keys=True)] for v in self.vertices}
        def recurse(left,taken):
            if not left:
                yield taken
                return
            v = min(left,key=lambda u:(bool(self.incoming[u]),len(incident[u]),u))
            if self.incoming[v]:
                yield from recurse(left-{v},taken)
            for i in incident[v]:
                if set(self.pairs[i])<=left:
                    yield from recurse(left-set(self.pairs[i]),taken|{i})
        yield from recurse(set(self.vertices),set())

    def viable(self):
        """Keep only the candidate matchings with all singleton demands met."""
        yield from (m for m in self.candidates() if sum(self.weight(m)))

    def counts(self):
        return tuple(map(sum,zip(*(self.weight(m) for m in self.viable())))) or (0,0)
