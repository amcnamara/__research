"""Planar cap counts for growing quadrilateral precoloring instances."""

from fractions import Fraction
from itertools import combinations, permutations

import networkx as nx

from four_cycle_precolorings_with_constant_permission_pins import TriangleExpansion, TriangulatedDisk
from four_terminals_for_pinned_plane_matchings import edge


RAYS = {"AB":(1,1,0,0), "AD":(1,0,0,1), "BC":(0,1,1,0), "CD":(0,0,1,1)}


def closing_count(source,cap):
    return sum(m*x*y for m,x,y in zip((3,6,6,6),source,cap,strict=True))


def tolerance(first,second):
    """Least relative error permitting an identical real answer on both totals."""
    return Fraction(abs(first-second),first+second) if first+second else Fraction()


def ray_coefficients(cap):
    a,b,c,d = cap
    if min(cap)<0 or a+c!=b+d:
        raise ValueError("invalid planar boundary vector")
    ab = min(a,b)
    return {"AB":ab, "AD":a-ab, "BC":b-ab, "CD":c-b+ab}


def turn(source):
    return TriangulatedDisk(source.edges,source.triangles,source.boundary[1:]+source.boundary[:1])


def join_disks(left,right):
    """Glue two boundary edges, preserving all primal edge and face incidences."""
    remap = {right.outer[0]:left.outer[0],right.outer[1]:left.outer[3],right.outer[2]:left.outer[2]}
    fresh = max(left.vertices)+1
    for i,v in enumerate(sorted(right.vertices-remap.keys())):
        remap[v] = fresh+i
    edges = list(left.edges)
    ids = {right.boundary[0][1]:left.boundary[3][1],right.boundary[1][1]:left.boundary[2][1]}
    for i,(a,b) in enumerate(right.edges):
        if i not in ids:
            ids[i] = len(edges)
            edges.append((remap[a],remap[b]))
    faces = left.triangles+tuple(tuple(ids[e] for e in row) for row in right.triangles)
    rim = left.boundary[:2]+tuple((remap[v],ids[e]) for v,e in right.boundary[2:])
    return TriangulatedDisk(edges,faces,rim)


def cube_strip(source,length):
    if length<0:
        raise ValueError("strip length must be nonnegative")
    cube = TriangulatedDisk.from_triangles(
        ((0,3,4),(0,1,4),(1,2,5),(1,4,5),(3,4,5),(2,3,5)),(0,3,2,1))
    for _ in range(length):
        source = join_disks(source,cube)
    return source


def first_pair_counts(length):
    k = 1<<length
    return ((0,8*k,8*k*k+4*k,8*k*k-4*k), (8*k,4*k,8*k*k-2*k,8*k*k+2*k))


class RayClosure:
    """Adjoin one of the four extremal caps and build its simple physical graph."""

    def __init__(self,source,ray,marked_wires=()):
        self.source = source
        self.ray = ray
        wires = ray in ("AB","AD")
        if ray not in RAYS or any(i not in (0,1) for i in marked_wires) or (marked_wires and not wires):
            raise ValueError("invalid cap or wire pin")
        # The same pairing permits equal colors along a wire and unequal colors
        # at the two terminals of a cubic vertex.
        groups = ((0,1),(2,3)) if ray in ("AB","CD") else ((0,3),(1,2))
        f = len(source.triangles)
        edges = []
        self.primal_ids = [None]*len(source.edges)
        for i,sides in enumerate(source.sides):
            if len(sides)==2:
                self.primal_ids[i] = len(edges)
                edges.append(sides)
        self.channels = []
        marks = []
        if wires:
            for j,(l,r) in enumerate(groups):
                start = f+4*j
                for p,socket in ((l,start),(r,start+1)):
                    e = source.boundary[p][1]
                    self.primal_ids[e] = len(edges)
                    edges.append((source.sides[e][0],socket))
                if j in marked_wires:
                    marks.append((start,self.primal_ids[source.boundary[l][1]]))
                inside = []
                for i,k in combinations(range(4),2):
                    if (i,k)!=(0,1):
                        inside.append((len(edges),i,k))
                        edges.append((start+i,start+k))
                self.channels.append((l,r,inside))
            vertices = f+8
        else:
            for j,ports in enumerate(groups):
                for p in ports:
                    e = source.boundary[p][1]
                    self.primal_ids[e] = len(edges)
                    edges.append((source.sides[e][0],f+j))
            self.middle = len(edges)
            edges.append((f,f+1))
            self.groups = groups
            vertices = f+2
        self.root_edges = tuple(edges)
        self.expansion = TriangleExpansion(vertices,edges)
        self.graph = self.expansion.graph
        self.pins = frozenset(self.expansion.opposite(v,e) for v,e in marks)
        self.factor = 4 if wires else 1  # two interior colorings per diamond and fixed wire color
        self.connectors = (3*f,3*(f+4)) if wires else ()

    def coloring(self,vertex_colors):
        colors = [-1]*len(self.root_edges)
        for (a,b),eid in zip(self.source.edges,self.primal_ids,strict=True):
            colors[eid] = (vertex_colors[a]^vertex_colors[b])-1
        port = [colors[self.primal_ids[e]] for _,e in self.source.boundary]
        for l,r,inside in self.channels:
            if port[l]!=port[r]:
                raise ValueError("different colors at the ends of a wire")
            other = sorted({0,1,2}-{port[l]})
            # In K4 opposite edges agree; 01 is replaced by the exterior wire.
            table = {(2,3):port[l],(0,2):other[0],(1,3):other[0],
                     (0,3):other[1],(1,2):other[1]}
            for eid,i,k in inside:
                colors[eid] = table[i,k]
        if not self.channels:
            l,r = self.groups[0]
            if port[l]==port[r]:
                raise ValueError("equal colors at a cap vertex")
            colors[self.middle], = {0,1,2}-{port[l],port[r]}
        full = self.expansion.coloring(colors)
        if any(full[e]==2 for e in self.pins):
            raise ValueError("prohibited color on a marked wire")
        return full


def connected_product(closures,words):
    """Take plane three-edge sums outside all the unknown disks and lift a full coloring."""
    if len(closures)!=len(words) or not closures or any(not c.connectors or c.pins for c in closures):
        raise ValueError("use a nonempty list of unpinned wire closures and their words")
    graph = nx.Graph()
    colors = {}
    for i,(c,word) in enumerate(zip(closures,words,strict=True)):
        edges = [edge((i,a),(i,b)) for a,b in c.graph.edges]
        graph.add_edges_from(edges)
        perm = (0,1,2)
        if i:
            old = (i-1,closures[i-1].connectors[1])
            new = (i,c.connectors[0])
            left,right = sorted(graph[old]),sorted(graph[new])
            old_colors = [colors[edge(old,u)] for u in left]
            new_colors = [word[edge(new[1],v[1])] for v in right]
            perm = next(p for p in permutations(range(3)) if [p[k] for k in new_colors]==old_colors)
        colors.update({edge((i,a),(i,b)):perm[k] for (a,b),k in word.items()})
        if i:
            graph.remove_nodes_from((old,new))
            for u,v in zip(left,right,strict=True):
                shade = colors.pop(edge(old,u))
                assert shade==colors.pop(edge(new,v))
                graph.add_edge(u,v)
                colors[edge(u,v)] = shade
    names = {v:j for j,v in enumerate(sorted(graph))}
    edges = list(graph.edges)
    final = TriangleExpansion(len(graph),[(names[a],names[b]) for a,b in edges])
    return final,final.coloring([colors[edge(a,b)] for a,b in edges])
