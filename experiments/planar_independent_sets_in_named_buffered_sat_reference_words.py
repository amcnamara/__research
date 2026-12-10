"""Encode planar independent sets at specified frames of the original buffered SAT reference."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from synthesizing_pauli_clause_updates import parity
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


@dataclass
class IndependentSetPrint:
    native: LastCellNativeWords
    fiber: BufferedSitePrograms
    masks: tuple
    offsets: tuple
    graph: nx.Graph
    coupling: int
    repeats: int

    def frame(self, field_bits, rng):
        """Select any named frame with the requested absolute fields and balanced changed rows."""
        n = len(self.graph)
        if not 0 <= field_bits < 1<<n:
            raise ValueError("field bits exceed the source vertex count")
        word = rng.getrandbits(self.fiber.sites)
        for v in range(n):
            bit = (field_bits>>v)&1
            for node in (n+3*v,n+3*v+1,n+3*v+2):
                mask = self.masks[node]
                if parity(word&mask) != self.offsets[node]^bit:
                    word ^= mask & -mask
        return word

    def logical(self, named):
        return sum((parity(named&self.masks[v])^self.offsets[v])<<v for v in self.graph)

    def from_physical(self, word):
        """Invert the ordinary native completion on its observed exterior names."""
        return sum((1^word[abs(self.native.mapping[v])]^int(self.native.mapping[v]<0))<<i
                   for i,v in enumerate(self.native.sites))


def numbered_pair_stars(factors, vertices, centers, decorated, seed):
    """Print signed pair bundles with selected low external names and recover the original physical numbering."""
    blocks = [tuple(range(30*v+1,30*v+31)) for v in range(vertices)]
    stars = []
    for a,b,target,count in factors:
        word = [site for ab in zip(blocks[a],blocks[b],strict=True) for site in ab]
        if target==0:
            word[0] *= -1
        stars.extend((j,tuple(word)) for j in range(len(stars),len(stars)+count))
    rows = ordinary_rows(stars)
    clauses = [clause for group in print_native(rows,decorated)[2] for clause in group]
    del rows, stars
    signed,mapping = transformed(clauses,Random(seed))
    del clauses
    low = [abs(mapping[blocks[v][0]]) for v in centers]
    names = sorted({abs(v) for v in mapping.values()}-set(low))
    renumber = {a:i+1 for i,a in enumerate(low+names)}
    physical_blocks = tuple(tuple(renumber[abs(mapping[s])] for s in block) for block in blocks)
    del mapping, names, low, blocks
    # Drop each old triple as it is renumbered. The decoder receives the same ordered stream.
    signed = list(signed)
    for i, clause in enumerate(signed):
        signed[i] = tuple(renumber[a] if a > 0 else -renumber[-a] for a in clause)
    del renumber
    native = LastCellNativeWords(signed)
    pos = {v:i for i,v in enumerate(native.sites)}
    masks = tuple(sum(1 << pos[v] for v in block) for block in physical_blocks)
    return native,masks


def independent_set_print(graph, decorated, *, coupling=1, repeats=None, seed=713980):
    if graph.is_directed() or nx.number_of_selfloops(graph):
        raise ValueError("supply a loopless undirected graph")
    graph = nx.convert_node_labels_to_integers(graph,ordering="sorted")
    n = len(graph)
    if not n or not nx.is_connected(graph) or not nx.check_planarity(graph)[0]:
        raise ValueError("supply a connected planar graph")
    if not isinstance(coupling,int) or coupling<1 or any(coupling*graph.degree(v)<=1 for v in graph):
        raise ValueError("each vertex must have a positive induced field multiplicity")
    if repeats is None:
        repeats = 2*n+31
    if not isinstance(repeats,int) or repeats<1:
        raise ValueError("repetition must be a positive integer")
    # Nodes 0,...,n-1 are logical. Every vertex receives a private triangle, attached by one field edge.
    multiplicities = Counter(tuple(sorted((a,b))) for a,b in graph.edges())
    factors = [(a,b,1,coupling*repeats*number) for (a,b),number in multiplicities.items()]
    for v in graph:
        p,c,d = n+3*v,n+3*v+1,n+3*v+2
        factors.extend(((v,p,0,(coupling*graph.degree(v)-1)*repeats),
                        (c,p,0,1),(c,d,1,1),(d,p,0,1)))
    native,masks = numbered_pair_stars(factors,4*n,[n+3*v+1 for v in graph],decorated,seed)
    fiber = BufferedSitePrograms(native.restriction(range(len(native.rows))),len(native.sites),n)
    if fiber.centers!=(1<<n)-1 or fiber.pinned != sum(masks[n:]) or len(fiber.changed)!=2*n:
        raise ArithmeticError("the actual receiver selected a different buffer")
    # Recover the gauge of the written reduction against the parsed signed rows.
    # This is decoding data for the reduction. The conditional sampler gets only its native row interface.
    actual = Counter(fiber.records)
    transport = nx.Graph()
    for a,b,target,copies in factors:
        mask = masks[a]|masks[b]
        if actual[mask,0]+actual[mask,1]!=copies or min(actual[mask,0],actual[mask,1]):
            raise ArithmeticError("a signed row multiplicity changed during numbering")
        transport.add_edge(a,b,delta=target^int(actual[mask,1]>0))
    offsets = {0:0}
    for a,b in nx.bfs_edges(transport,0):
        offsets[b] = offsets[a]^transport[a][b]["delta"]
    if any(offsets[a]^offsets[b]!=data["delta"] for a,b,data in transport.edges(data=True)):
        raise ArithmeticError("the received signs do not transport the prescribed source")
    return IndependentSetPrint(native,fiber,masks,tuple(offsets[v] for v in range(4*n)),graph,coupling,repeats)


def independent_coefficients(partition, weight, sites, edges, coupling, repeats):
    """Read the old independence polynomial from one exact named partition at the aligned frame."""
    if 2*coupling<=sites:
        raise ValueError("the collision penalty must separate the independent coefficients")
    w = Fraction(weight)
    t = w**repeats
    if not 0<t<1 or (1<<sites)*t>=1:
        raise ValueError("the next weight layer must contribute less than one unit")
    value = Fraction(partition) / ((1<<(29*sites))*w**sites)
    top = coupling*edges
    coefficients = [0]*(sites+1)
    for loss in range(top+1):
        coefficient = value.numerator//value.denominator
        size = top-loss
        if 0<=size<=sites:
            coefficients[size] = coefficient
        elif coefficient:
            raise ArithmeticError("a coefficient precedes the possible independent sizes")
        value = (value-coefficient)/t
    return tuple(coefficients)


def triangle_rich_cubic(graph):
    """Replace each edge by a three-edge path and give each new vertex one rooted ornament."""
    if set(dict(graph.degree).values())!={3}:
        raise ValueError("the input must be cubic")
    graph = nx.convert_node_labels_to_integers(graph,ordering="sorted")
    result = nx.Graph()
    result.add_nodes_from(graph)
    next_id = len(graph)
    triangles = []
    for u,v in graph.edges():
        a,b = next_id,next_id+1
        next_id += 2
        result.add_edges_from(((u,a),(a,b),(b,v)))
        for attachment in (a,b):
            p,x,y,z,t = range(next_id,next_id+5)
            next_id += 5
            result.add_edges_from(((attachment,p),(p,x),(p,y),(x,z),(x,t),(y,z),(y,t),(z,t)))
            triangles.append((x,z,t))
    return result,tuple(triangles)
