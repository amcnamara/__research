"""Transfer a fixed four-cycle precoloring to three or four disjoint cubic permission pins."""

from collections import defaultdict
from itertools import combinations, permutations, product

import networkx as nx

from four_terminals_for_pinned_plane_matchings import edge
from planar_four_terminal_coloring_relations import move, primitives
from regular_completions_on_half_clique_permissions import normalized


def pattern(word):
    return tuple(list(dict.fromkeys(word)).index(x) for x in word)


class TriangulatedDisk:
    """A plane cellulation with edge IDs, triangular inner faces and one oriented quadrilateral."""

    def __init__(self,edges,triangles,boundary):
        self.edges = tuple(tuple(e) for e in edges)
        self.triangles = tuple(tuple(f) for f in triangles)
        self.boundary = tuple(tuple(d) for d in boundary)   # (initial vertex, edge ID)
        self.outer = tuple(v for v,_ in self.boundary)
        if len(set(self.outer))!=4 or len(self.outer)!=4 or any(a==b for a,b in self.edges):
            raise ValueError("expected a loopless disk with a simple quadrilateral boundary")
        self.vertices = {v for e in self.edges for v in e}
        if any(len(f)!=3 for f in self.triangles) or not self.triangles:
            raise ValueError("bounded faces must be triangles")
        for i,(v,e) in enumerate(self.boundary):
            if set(self.edges[e])!={v,self.outer[(i+1)%4]}:
                raise ValueError("inconsistent oriented outer cycle")
        links = {v:nx.MultiGraph() for v in self.vertices}
        incidence = [[] for _ in self.edges]
        faces = (*self.triangles,tuple(e for _,e in self.boundary))
        for i,f in enumerate(faces):
            by_vertex = defaultdict(list)
            if len(set(f))!=len(f) or any(e<0 or e>=len(self.edges) for e in f):
                raise ValueError("invalid face edge list")
            for e in f:
                incidence[e].append(i)
                a,b = self.edges[e]
                by_vertex[a].append(e)
                by_vertex[b].append(e)
            if len(by_vertex)!=len(f) or any(len(pair)!=2 for pair in by_vertex.values()):
                raise ValueError("each face must be a cycle")
            for v,(a,b) in by_vertex.items():
                links[v].add_edge(a,b)
        if (any(len(f)!=2 or f[0]==f[1] for f in incidence)
                or any(not nx.is_connected(g) or any(d!=2 for _,d in g.degree()) for g in links.values())
                or len(self.vertices)-len(self.edges)+len(faces)!=2
                or not nx.is_connected(nx.Graph(self.edges))):
            raise ValueError("cellulation is not a connected sphere with the designated outer face")
        self.sides = tuple(tuple(i for i in f if i<len(self.triangles)) for f in incidence)
        self.adjacency = {v:[] for v in self.vertices}
        for e,(a,b) in enumerate(self.edges):
            self.adjacency[a].append((e,b))
            self.adjacency[b].append((e,a))

    @classmethod
    def from_triangles(cls,triangles,outer):
        triangles = tuple(tuple(r) for r in triangles)
        outer = tuple(outer)
        edges = sorted({edge(a,b) for row in triangles for a,b in combinations(row,2)})
        index = {e:i for i,e in enumerate(edges)}
        faces = [tuple(index[edge(a,b)] for a,b in combinations(row,2)) for row in triangles]
        rim = tuple((v,index[edge(v,outer[(i+1)%4])]) for i,v in enumerate(outer))
        return cls(edges,faces,rim)


def boundary_cap(differences):
    mode = pattern(differences)
    choices = {(0,0,0,0):("square",0,0), (0,0,1,1):("rim",502,0),
               (0,1,1,0):("rim",502,1), (0,1,0,1):("cube",27,0)}
    name,mask,turn = choices[mode]
    piece = primitives()[name]
    options = [(move(b,turn),dict(zip(piece.edges,w,strict=True))) for m,rows in piece.rows.items()
               if not m&~mask for b,w in rows]
    assert len(options)==2
    return piece,move(piece.ports,turn),piece.pins(mask),options


class PrecoloringCompletion:
    def __init__(self,source,precolor):
        self.source = source
        self.precolor = tuple(precolor)
        if len(self.precolor)!=4 or any(c not in range(4) for c in self.precolor):
            raise ValueError("use four named boundary colors from the four-element palette")
        differences = tuple(self.precolor[i]^self.precolor[(i+1)%4] for i in range(4))
        if 0 in differences:
            raise ValueError("boundary colors must form a proper cycle")
        cap,ports,marked,choices = boundary_cap(differences)
        self.choices = []
        for boundary,word in choices:
            perm = next(p for p in permutations(range(3))
                        if tuple(p[d-1] for d in differences)==boundary)
            self.choices.append((boundary,word,perm))
        base = len(source.triangles)
        cap_name = {v:base+i for i,v in enumerate(sorted(cap.graph))}
        root_n = base+len(cap.graph)
        outside = {e:cap_name[v] for (_,e),v in zip(source.boundary,ports,strict=True)}
        root_edges = [s if len(s)==2 else (s[0],outside[e]) for e,s in enumerate(source.sides)]
        self.cap_edges = tuple(cap.edges)
        marked_ids = []
        for a,b in self.cap_edges:
            if (a,b) in marked:
                marked_ids.append(len(root_edges))
            root_edges.append((cap_name[a],cap_name[b]))
        self.root_edges = tuple(root_edges)
        incident = [[] for _ in range(root_n)]
        for e,(a,b) in enumerate(root_edges):
            if a==b:
                raise ValueError("a loop in the cubic dual prevents proper coloring")
            incident[a].append(e)
            incident[b].append(e)
        assert all(len(r)==3 for r in incident)
        self.incident = incident
        sockets = {(v,e):3*v+i for v,row in enumerate(incident) for i,e in enumerate(row)}
        self.joins = tuple(edge(sockets[a,e],sockets[b,e]) for e,(a,b) in enumerate(root_edges))
        self.reference = normalized((3*v+i,3*v+j) for v in range(root_n)
                                    for i,j in combinations(range(3),2))
        self.graph = nx.Graph()
        self.graph.add_edges_from(self.reference)
        self.graph.add_edges_from(self.joins)
        # Mark the internal edge opposite the old pin at a different assigned
        # endpoint for each pin. The ordinary triangle factor then works for all.
        assigned = next(s for s in product(*(root_edges[e] for e in marked_ids)) if len(set(s))==len(s))
        self.pins = frozenset(edge(*(sockets[v,f] for f in incident[v] if f!=e))
                              for e,v in zip(marked_ids,assigned,strict=True))
        assert self.pins<=self.reference and len(self.pins)==len(marked_ids)
        assert all(d==3 for _,d in self.graph.degree())

    def lift(self,assignment,choice=0):
        source = self.source
        if (set(assignment)!=source.vertices or any(c not in range(4) for c in assignment.values())
                or tuple(assignment[v] for v in source.outer)!=self.precolor
                or any(assignment[a]==assignment[b] for a,b in source.edges)):
            raise ValueError("expected a full proper extension of the specified vertex colors")
        if choice not in (0,1):
            raise ValueError("the lift has precisely two choices")
        _,interior,perm = self.choices[choice]
        root = [perm[(assignment[a]^assignment[b])-1] for a,b in source.edges]
        root.extend(interior[e] for e in self.cap_edges)
        result = dict(zip(self.joins,root,strict=True))
        for v,ids in enumerate(self.incident):
            for i,e in enumerate(ids):
                result[edge(3*v+(i+1)%3,3*v+(i+2)%3)] = root[e]
        return result

    def decode(self,word):
        if (word.keys()!=normalized(self.graph.edges) or any(word[e]==2 for e in self.pins)
                or any({word[edge(v,w)] for w in self.graph[v]}!={0,1,2} for v in self.graph)):
            raise ValueError("expected a complete proper pinned coloring")
        source = self.source
        colors = [word[e] for e in self.joins]
        inside = dict(zip(self.cap_edges,colors[len(source.edges):],strict=True))
        boundary = tuple(colors[e] for _,e in source.boundary)
        choice = next(i for i,(b,w,_) in enumerate(self.choices) if b==boundary and w==inside)
        perm = self.choices[choice][2]
        inverse = {p:j+1 for j,p in enumerate(perm)}
        first = source.outer[0]
        result = {first:self.precolor[0]}
        queue = [first]
        for v in queue:
            for e,w in source.adjacency[v]:
                c = result[v]^inverse[colors[e]]
                if w in result:
                    assert result[w]==c
                else:
                    result[w] = c
                    queue.append(w)
        assert tuple(result[v] for v in source.outer)==self.precolor
        return result,choice


def compile_precoloring(edges,triangles,boundary,precolor):
    """Looped or improperly precolored input maps to a fixed three-pin NO with its legal factor."""
    edges = tuple(edges)
    precolor = tuple(precolor)
    if len(precolor)!=4 or any(c not in range(4) for c in precolor):
        raise ValueError("expected four boundary entries in the named palette")
    if any(a==b for a,b in edges) or any(c==precolor[(i+1)%4] for i,c in enumerate(precolor)):
        wheel = TriangulatedDisk.from_triangles(((0,1,4),(1,2,4),(2,3,4),(3,0,4)),range(4))
        return PrecoloringCompletion(wheel,(0,1,2,3))
    return PrecoloringCompletion(TriangulatedDisk(edges,triangles,boundary),precolor)
