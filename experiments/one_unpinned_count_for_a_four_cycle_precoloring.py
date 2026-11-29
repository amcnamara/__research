"""Read the fixed-boundary extension counts from one unpinned, always-colorable plane cubic host."""

from functools import cache
from itertools import product

from four_cycle_precolorings_with_constant_permission_pins import TriangleExpansion
from planar_four_terminal_coloring_relations import primitives


def spectrum(counts):
    a,b,c,d = counts
    if min(counts)<0 or a+c!=b+d:
        raise ValueError("the four counts must satisfy the planar coloring identity")
    return a+2*b,c+d,a-b


def count_from_spectrum(values,repeats):
    x,y,z = values
    return x*8**repeats+3*y*4**repeats+5*z*2**repeats


def read_counts(total,repeats,extension_bound):
    """Read balanced low digits and validate the full integer numerical promise."""
    base = 1<<repeats
    if total<0 or base<=10*extension_bound or total%base:
        raise ValueError("invalid count or insufficient digit separation")
    quotient,small = divmod(total//base,base)
    if 2*small>=base:
        small -= base
        quotient += 1
    x,middle = divmod(quotient,base)
    if small%5 or middle%3:
        raise ValueError("inconsistent spectral multiplicities")
    y,z = middle//3,small//5
    if (x-z)%3 or (y-z)%2:
        raise ValueError("inconsistent boundary counts")
    b,c = (x-z)//3,(y-z)//2
    result = b+z,b,c,c+z
    if min(result)<0 or max(result)>extension_bound or count_from_spectrum(spectrum(result),repeats)!=total:
        raise ValueError("recovered digits violate the source bounds")
    return result


@cache
def interior_choices(name):
    p = primitives()[name]
    out = {}
    for rows in p.rows.values():
        for w,inside in rows:
            out.setdefault(w,inside)
    return out


class UnpinnedCountRing:
    def __init__(self,source,repeats=None):
        self.source = source
        self.extension_bound = 4**(len(source.vertices)-4)
        if repeats is None:
            repeats = 2*(len(source.vertices)-4)+4
        if not isinstance(repeats,int) or repeats<1:
            raise ValueError("use at least one pair of strips")
        self.repeats = repeats
        root_edges = []
        self.raw_edges = [None]*len(source.edges)
        for e,sides in enumerate(source.sides):
            if len(sides)==2:
                self.raw_edges[e] = len(root_edges)
                root_edges.append(sides)
        ports = [tuple(source.sides[e][0] for _,e in source.boundary)]
        self.strips = []
        root_n = len(source.triangles)
        for _ in range(repeats):
            for name in ("square","cube"):
                p = primitives()[name]
                labels = {v:i+root_n for i,v in enumerate(sorted(p.graph))}
                low = len(root_edges)
                root_edges.extend((labels[a],labels[b]) for a,b in p.edges)
                self.strips.append((name,range(low,len(root_edges))))
                ports.append(tuple(labels[v] for v in p.ports))
                root_n += len(p.graph)
        self.leg_ids = [[None]*4 for _ in ports]
        for i,left in enumerate(ports):
            j = (i+1)%len(ports)
            right = ports[j]
            for a,b in ((3,0),(2,1)):
                self.leg_ids[i][a] = self.leg_ids[j][b] = len(root_edges)
                root_edges.append((left[a],right[b]))
        for k,(_,e) in enumerate(source.boundary):
            self.raw_edges[e] = self.leg_ids[0][k]
        self.root_edges = tuple(root_edges)
        self.expansion = TriangleExpansion(root_n,root_edges)
        self.graph = self.expansion.graph
        self.reference = self.expansion.reference

    def decode(self,count):
        return read_counts(count,self.repeats,self.extension_bound)

    def lift_unconditioned(self,vertex_colors):
        """Produce a passing native coloring from any proper unconstrained source coloring."""
        if set(vertex_colors)!=self.source.vertices or any(c not in range(4) for c in vertex_colors.values()):
            raise ValueError("expected all vertices colored with the four-element palette")
        root = [-1]*len(self.root_edges)
        def paint(e,c):
            if root[e] not in (-1,c):
                raise ValueError("inconsistent shared colors")
            root[e] = c
        for e,(i,j) in enumerate(self.source.edges):
            diff = vertex_colors[i]^vertex_colors[j]
            if not diff:
                raise ValueError("improper source coloring")
            paint(self.raw_edges[e],diff-1)
        a,b,c,d = (root[e] for e in self.leg_ids[0])
        incoming,end = (d,c),(a,b)
        for k in range(self.repeats):
            s,t = incoming
            u,v = end
            first = interior_choices("square")
            second = interior_choices("cube")
            spans = next(((s,t,y,x),(x,y,v,u)) for x,y in product(range(3),repeat=2)
                         if (s,t,y,x) in first and (x,y,v,u) in second)
            for j,boundary in enumerate(spans,2*k):
                name,ids = self.strips[j]
                for e,color in zip(ids,interior_choices(name)[boundary],strict=True):
                    paint(e,color)
                for e,color in zip(self.leg_ids[j+1],boundary,strict=True):
                    paint(e,color)
            incoming = end
        return self.expansion.coloring(root)
