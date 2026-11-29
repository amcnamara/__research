"""Synthesize four-leg pinned plane cubic disks by joining their exact color relations."""

from dataclasses import dataclass
from functools import cache
from itertools import product

import networkx as nx

from four_terminals_for_pinned_plane_matchings import FourPole, edge


def active_swap(word):
    return tuple(1-c if c<2 else 2 for c in word)


def canonical(word):
    return min(word,active_swap(word))


def orbit(word):
    return (word,active_swap(word))


WORDS = tuple(w for w in product(range(3),repeat=4)
              if (w[0]+1)^(w[1]+1)^(w[2]+1)^(w[3]+1)==0)
ORBIT_REPS = sorted(set(map(canonical,WORDS)))
ACTIVE = ((0,0,0,0),(0,0,1,1),(0,1,0,1),(0,1,1,0))
CROSSED = frozenset((a,b,a,b) for a,b in product(range(3),repeat=2))


def matrix(words):
    rows = [0]*9
    for a,b,c,d in words:
        rows[3*a+b] |= 1<<(3*d+c)
    return tuple(rows)


@cache
def words_of(rows):
    return frozenset(w for w in WORDS if rows[3*w[0]+w[1]]>>(3*w[3]+w[2])&1)


def permitted_relations():
    """Klein conservation, global active swap, and both sides of the active sum."""
    for mask in range(1<<len(ORBIT_REPS)):
        reps = {w for i,w in enumerate(ORBIT_REPS) if mask>>i&1}
        if bool(reps&{ACTIVE[0],ACTIVE[2]})==bool(reps&{ACTIVE[1],ACTIVE[3]}):
            yield matrix(w for r in reps for w in orbit(r))


def move(ports,symmetry):
    p = ports[::-1] if symmetry>=4 else ports
    shift = symmetry%4
    return p[shift:]+p[:shift]


@cache
def symmetries(rows):
    return tuple(matrix(move(w,s) for w in words_of(rows)) for s in range(8))


@cache
def union_rows(mask,right):
    result = 0
    while mask:
        bit = mask&-mask
        result |= right[bit.bit_length()-1]
        mask -= bit
    return result


def serial(left,right):
    return tuple(union_rows(mask,right) for mask in left)


@dataclass
class Disk:
    graph: nx.Graph
    ports: tuple
    pins: frozenset


@cache
def primitives():
    square = nx.cycle_graph(4)
    cube = nx.cubical_graph()
    rim = nx.circular_ladder_graph(5)
    crossbar = rim.copy()
    cube.remove_nodes_from((0,1))
    rim.remove_nodes_from((0,1))
    crossbar.remove_nodes_from((0,5))
    return {name:FourPole(g,p) for name,g,p in (
        ("square",square,(0,1,2,3)),("cube",cube,(4,3,2,7)),
        ("rim",rim,(5,4,2,6)),("crossbar",crossbar,(4,1,6,9)))}


@dataclass(frozen=True)
class Recipe:
    size: int
    symmetry: int
    primitive: str = ""
    allowed: int = 0
    left: tuple = ()
    right: tuple = ()


@cache
def synthesize():
    """Keep one smallest construction per relation using the four listed seeds and serial joins."""
    programs = {}
    by_size = {}
    seeds = {}
    for name,piece in primitives().items():
        size = len(piece.graph)
        for allowed in range(1<<len(piece.edges)):
            r = matrix(piece.table(allowed))
            seeds.setdefault(size,{}).setdefault(r,(name,allowed))
    def add(result,size,**parts):
        if result in programs:
            return
        for symmetry,t in enumerate(symmetries(result)):
            if t not in programs:
                programs[t] = Recipe(size,symmetry,**parts)
                by_size[size].append(t)
    for size in range(4,31,2):
        by_size[size] = []
        for r,(name,mask) in seeds.get(size,{}).items():
            add(r,size,primitive=name,allowed=mask)
        for smaller in range(4,size-3,2):
            for left in by_size[smaller]:
                for right in by_size[size-smaller]:
                    add(serial(left,right),size,left=left,right=right)
    if set(programs)!=set(permitted_relations()):
        raise AssertionError("the finite construction did not cover the characterized supports")
    return programs


def build(rows,programs=None):
    if programs is None:
        programs = synthesize()
    node = programs[rows]
    if node.primitive:
        p = primitives()[node.primitive]
        rename = {v:i for i,v in enumerate(sorted(p.graph))}
        graph = nx.relabel_nodes(p.graph,rename)
        pins = frozenset(edge(rename[a],rename[b]) for a,b in p.pins(node.allowed))
        ports = tuple(rename[v] for v in p.ports)
    else:
        a,b = build(node.left,programs),build(node.right,programs)
        n = len(a.graph)
        # NetworkX normally enumerates by insertion order. The stored integer
        # names, including cube vertex names, determine physical addresses.
        graph = a.graph.copy()
        graph.add_edges_from((n+i,n+j) for i,j in b.graph.edges)
        left = a.ports
        right = tuple(n+v for v in b.ports)
        graph.add_edges_from(((left[3],right[0]),(left[2],right[1])))
        pins = a.pins|{(n+i,n+j) for i,j in b.pins}
        ports = (left[0],left[1],right[2],right[3])
    return Disk(graph,move(ports,node.symmetry),pins)


def occupancy(rows):
    return frozenset(sum((c==2)<<i for i,c in enumerate(w)) for w in words_of(rows))


def phase_complete_crossings():
    return sorted((t for t in synthesize() if occupancy(t)=={0,5,10,15}
                   and CROSSED<=words_of(t)),key=lambda t:(synthesize()[t].size,t))
