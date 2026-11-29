"""Ordinary surface four-coloring queries for arbitrary pins on a connected plane cubic graph."""

from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

from prescribed_edges_in_plane_cubic_even_factors import edge
from regular_completions_on_half_clique_permissions import half_set_from_color


def facial_walks(rotation):
    following = {(v,w):(v,ns[(i+1)%len(ns)]) for v,ns in rotation.items() for i,w in enumerate(ns)}
    if any((w,v) not in following for v,w in following):
        raise ValueError("unmatched edge incidence")
    unseen = set(following)
    faces = []
    while unseen:
        start = next(iter(unseen))
        dart = start
        face = []
        while dart in unseen:
            unseen.remove(dart)
            face.append(dart[0])
            dart = following[dart[::-1]]
        if dart!=start:
            raise ValueError("rotation did not close a face")
        faces.append(tuple(face))
    return faces


def genus(rotation):
    if len(rotation)==1 and not next(iter(rotation.values())):
        return 0
    chi = len(rotation)-sum(map(len,rotation.values()))//2+len(facial_walks(rotation))
    if chi>2 or chi%2:
        raise ValueError("invalid connected orientable rotation system")
    return (2-chi)//2


def minor_rotation(rotation,inequalities,identifications):
    """Delete unneeded edges and trace the boundary of each contracted ribbon tree."""
    forest = set()
    union = nx.utils.UnionFind(rotation)
    for a,b in identifications:
        if union[a]!=union[b]:
            forest.add(edge(a,b))
            union.union(a,b)
    name = {v:min(group) for group in union.to_sets() for v in group}
    retained = {}
    for e in inequalities:
        a,b = (name[v] for v in e)
        if a==b:
            return None
        retained.setdefault(edge(a,b),e)
    keep = set(retained.values())
    live = keep|forest
    following = {}
    for v,neighbors in rotation.items():
        row = [w for w in neighbors if edge(v,w) in live]
        for i,w in enumerate(row):
            following[v,w] = (v,row[(i+1)%len(row)])
    outgoing = {}
    for a,b in keep:
        outgoing[name[a],name[b]] = (a,b)
        outgoing[name[b],name[a]] = (b,a)
    final = {i:[] for i in set(name.values())}
    for (v,w),start in outgoing.items():
        if final[v]:
            continue
        dart = start
        while True:
            final[v].append(name[dart[1]])
            dart = following[dart]
            while edge(*dart) in forest:
                dart = following[dart[::-1]]
            if dart==start:
                break
    if sum(map(len,final.values()))!=2*len(keep):
        raise AssertionError("contracted rotation lost a retained edge")
    return final,name


@dataclass
class ColorCase:
    rotation: dict
    image: tuple

    @property
    def graph(self):
        return nx.from_dict_of_lists(self.rotation)

    def faces(self,word):
        if (set(word)!=set(self.rotation) or any(c not in range(4) for c in word.values())
                or any(word[a]==word[b] for a,row in self.rotation.items() for b in row)):
            raise ValueError("expected a proper named ordinary four-coloring")
        return tuple(word[v] for v in self.image)


def quadrilateral_case(source,precolor):
    """One toroidal ordinary coloring query enforcing both opposite-vertex comparisons."""
    rim = source.outer
    if len(precolor)!=4 or any(c not in range(4) for c in precolor):
        raise ValueError("expected four supplied palette names")
    if any(precolor[i]==precolor[(i+1)%4] for i in range(4)):
        return None
    # The cellulation labels need not start at zero.
    names = tuple(sorted(source.vertices))
    number = {v:i for i,v in enumerate(names)}
    base = {edge(number[a],number[b]) for a,b in source.edges}
    chords = [edge(number[rim[i]],number[rim[i+2]]) for i in range(2)]
    plane = nx.Graph()
    plane.add_nodes_from(range(len(names)))
    plane.add_edges_from(base|{chords[0]})
    ok,embedding = nx.check_planarity(plane)
    if not ok:
        raise AssertionError("the first outer-face diagonal must fit on the sphere")
    rotation = {v:list(embedding.neighbors_cw_order(v)) for v in plane}
    a,b = chords[1]
    if b not in rotation[a]:
        rotation[a].append(b)
        rotation[b].append(a)
    same = [e for i,e in enumerate(chords) if precolor[i]==precolor[i+2]]
    out = minor_rotation(rotation,base|(set(chords)-set(same)),same)
    if out is None:
        return None
    final,image = out
    return ColorCase(final,tuple(image[i] for i in range(len(names))))


class EdgeCylinders:
    """One four-rail cylinder per comparison between two specified dual edges."""

    def __init__(self,base,comparisons):
        self.base_order = len(base)
        self.base_edges = {edge(a,b) for a,b in base.edges}
        if set(base)!=set(range(len(base))) or nx.number_of_selfloops(base):
            raise ValueError("expected a loopless planar base numbered from zero")
        pregraph = base.copy()
        self.spokes = []
        mouth_pairs = []
        for pair in comparisons:
            mouths = []
            for a,b in pair:
                if edge(a,b) not in self.base_edges:
                    raise ValueError("missing base edge at a cylinder mouth")
                start = len(pregraph)
                mouth = tuple(range(start,start+4))
                nx.add_cycle(pregraph,mouth)
                for i,v in enumerate(mouth):
                    u = a if i<2 else b
                    self.spokes.append(edge(u,v))
                    pregraph.add_edge(u,v)
                mouths.append(mouth)
            mouth_pairs.append(mouths)
        planar,embed = nx.check_planarity(pregraph)
        if not planar:
            raise AssertionError("edge-attached planar square mouths overlapped")
        self.rotation = {v:list(embed.neighbors_cw_order(v)) for v in pregraph}
        rim = {frozenset(w):w for w in facial_walks(self.rotation) if len(w)==4 and len(set(w))==4}
        self.rails = []
        for m1,m2 in mouth_pairs:
            left,right = rim[frozenset(m1)],rim[frozenset(m2)]
            # The boundary orientations of two removed disks run oppositely along a tube.
            rev = right[::-1]
            for shift in range(4):
                aligned = rev[shift:]+rev[:shift]
                pairs = list(zip(left,aligned,strict=True))
                # Use branch labels, even when the original two edges share endpoints.
                pairs_at_ends = [(m1.index(a)//2,m2.index(b)//2) for a,b in pairs]
                if len(set(pairs_at_ends))==4:
                    break
            else:
                raise AssertionError("failed cyclic K2,2 alignment")
            group = {}
            for (a,b),ports in zip(pairs,pairs_at_ends,strict=True):
                for v,w,walk in ((a,b,left),(b,a,right)):
                    prev = walk[walk.index(v)-1]
                    slot = self.rotation[v].index(prev)+1
                    self.rotation[v].insert(slot,w)
                group[ports] = edge(a,b)
            self.rails.append(group)
        if genus(self.rotation)!=len(mouth_pairs):
            raise AssertionError("four parallel rails did not install one orientable handle")

    def case(self,modes):
        keep = set(self.base_edges)
        same = list(self.spokes)
        for rails,mode in zip(self.rails,modes,strict=True):
            if mode=="four":
                keep.update(rails.values())
            elif mode=="first":
                keep.update((rails[0,0],rails[0,1]))
            elif mode in ("direct","reverse"):
                other = int(mode=="reverse")
                same.extend((rails[0,other],rails[1,1-other]))
            else:
                raise ValueError("unknown color-equality case")
        out = minor_rotation(self.rotation,keep,same)
        if out is None:
            return None
        rotation,image = out
        return ColorCase(rotation,tuple(image[i] for i in range(self.base_order)))


def partitions(pins,all_equal=False):
    pins = tuple(sorted(pins))
    if all_equal or len(pins)<=1:
        yield (pins,) if pins else ()
        return
    for mask in range(1,(1<<(len(pins)-1))):
        groups = ([pins[0]],[])
        for i,e in enumerate(pins[1:]):
            groups[(mask>>i)&1].append(e)
        yield tuple(tuple(g) for g in groups)


def cases(plane,pins,all_equal=False):
    pins = set(pins)
    if not pins<=plane.dual.keys():
        raise ValueError("pin outside the cubic graph")
    if any(a==b for a,b in plane.dual.values()):
        return
    base = nx.Graph()
    base.add_nodes_from(range(len(plane.faces)))
    base.add_edges_from(plane.dual.values())
    for groups in partitions(pins,all_equal):
        pairs = [(plane.dual[group[0]],plane.dual[e]) for group in groups for e in group[1:]]
        handles = EdgeCylinders(base,pairs)
        for modes in product(("direct","reverse","four"),repeat=len(pairs)):
            yield groups,modes,handles.case(modes)


def coloring_to_native(plane,pins,faces):
    diff = {e:faces[a]^faces[b] for e,(a,b) in plane.dual.items()}
    unused = {1,2,3}-{diff[e] for e in pins}
    if 0 in diff.values() or not unused:
        raise ValueError("the supplied face word cannot avoid one color on the pins")
    missing = min(unused)
    order = sorted({1,2,3}-{missing})+[missing]
    colors = {e:order.index(c) for e,c in diff.items()}
    factor,half = half_set_from_color(plane.graph,colors)
    return colors,factor,half


class PaletteGraph:
    """A single ordinary graph with 24 labeled colorings per native perfect pair."""

    def __init__(self,plane,pins):
        self.plane = plane
        self.pins = tuple(sorted(set(pins)))
        if not set(self.pins)<=plane.dual.keys() or any(a==b for a,b in plane.dual.values()):
            raise ValueError("expected a loopless face dual and valid pins")
        f = len(plane.faces)
        self.anchors = (0,f,f+1,f+2)
        base = nx.Graph()
        base.add_nodes_from(range(f+3))
        base.add_edges_from(plane.dual.values())
        base.add_edges_from(combinations(self.anchors,2))
        self.helpers = []
        tubes = []
        for pin in self.pins:
            x,y = plane.dual[pin]
            for bucket in ((0,1),(2,3)):
                u = len(base)
                base.add_edges_from(((u,x),(u,y)))
                forbidden = tuple(self.anchors[i] for i in range(4) if i not in bucket)
                tubes.append(((u,x),forbidden))
                self.helpers.append((u,x,y,bucket))
        handles = EdgeCylinders(base,tubes)
        self.case = handles.case(("first",)*len(tubes))
        assert self.case.image==tuple(range(len(base)))
        self.graph = self.case.graph

    def decode(self,word):
        self.case.faces(word)
        frame = {word[v]:i for i,v in enumerate(self.anchors)}
        face = [frame[word[v]] for v in range(len(self.plane.faces))]
        colors = {e:(2,0,1)[(face[x]^face[y])-1] for e,(x,y) in self.plane.dual.items()}
        assert all(colors[e]!=2 for e in self.pins)
        factor,half = half_set_from_color(self.plane.graph,colors)
        return colors,factor,half

    def lift(self,colors,palette=(0,1,2,3)):
        if set(palette)!=set(range(4)) or len(palette)!=4 or set(colors)!=self.plane.dual.keys():
            raise ValueError("expected a complete named cubic coloring and palette permutation")
        dual = [[] for _ in self.plane.faces]
        for e,(a,b) in self.plane.dual.items():
            c = colors[e]
            if c not in (0,1,2) or (c==2 and e in self.pins):
                raise ValueError("invalid edge color at a pin or outside the palette")
            diff = (2,3,1)[c]
            dual[a].append((b,diff))
            dual[b].append((a,diff))
        frame = {0:0}
        queue = [0]
        for v in queue:
            for w,diff in dual[v]:
                c = frame[v]^diff
                if w not in frame:
                    frame[w] = c
                    queue.append(w)
                elif frame[w]!=c:
                    raise ValueError("edge differences are inconsistent around a face cycle")
        frame.update(zip(self.anchors,range(4),strict=True))
        for u,x,y,bucket in self.helpers:
            unused = set(bucket)-{frame[x],frame[y]}
            if len(unused)!=1:
                raise ValueError("the two ends of a marked dual edge lie in the same color pair")
            frame[u], = unused
        return {v:palette[c] for v,c in frame.items()}
