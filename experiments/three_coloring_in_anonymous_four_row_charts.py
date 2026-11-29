"""Encode graph 3-coloring in the existence of a four-row chart at pair codegree two."""

from itertools import product


def projection(rows,x):
    return sum(((x&mask).bit_count()%2)<<i for i,mask in enumerate(rows))


def kernel_projection(v):
    """Rank-two map on three bits with kernel {0,v}."""
    forms = [x for x in range(1,8) if (x&v).bit_count()%2==0]
    return tuple(forms[:2])


COLOR_STATES = (3,5,7)  # bit zero is one, and bits one and two form a nonzero color
ID2 = (1,2)


class ColoringCharts:
    def __init__(self,n,edges):
        edges = tuple(tuple(sorted(edge)) for edge in edges)
        if n<1 or len(set(edges))!=len(edges) or any(not 0<=a<b<n for a,b in edges):
            raise ValueError("expected a nonempty simple graph on range(n)")
        self.n = n
        self.edges = edges
        self.modules = []
        self.interfaces = []
        self.rows = []
        self.next_name = 1
        self.vertices = [self.module(3) for _ in range(n)]
        self.checks = {}
        for e in edges:
            for color in (1,2,3):
                self.checks[e,color] = self.module(3)
        for i in (*self.vertices,*self.checks.values()):
            for forbidden in (1,2,4,6):
                self.interface((i,self.module(2),self.module(2)),
                               (kernel_projection(forbidden),ID2,ID2))
        for (a,b),color in self.checks:
            # The functional vanishes exactly at zero and this color.
            mask = {1:2,2:1,3:3}[color]<<1
            for vertex,check_bit in ((a,2),(b,4)):
                self.interface((self.vertices[vertex],self.checks[(a,b),color],self.module(2)),
                               ((1,mask),(1,check_bit),ID2))

    def module(self,bits):
        side = 1<<bits
        names = tuple(tuple(range(self.next_name+j*side,self.next_name+(j+1)*side))
                      for j in range(3))
        self.next_name += 3*side
        index = len(self.modules)
        self.modules.append(names)
        A,B,C = names
        self.rows.extend((ax,by,C[x^y]) for x,ax in enumerate(A) for y,by in enumerate(B))
        return index

    def interface(self,indices,maps):
        self.interfaces.append((indices,maps))
        shores = [self.modules[i][s] for s,i in enumerate(indices)]
        options = [[(name,projection(f,x)) for x,name in enumerate(side)]
                   for side,f in zip(shores,maps)]
        self.rows.extend((a,b,c) for (a,x),(b,y),(c,z) in product(*options) if x^y^z==0)

    def extending_chart(self,colors):
        if len(colors)!=self.n or any(c not in (1,2,3) for c in colors):
            raise ValueError("each vertex needs a named color")
        if any(colors[a]==colors[b] for a,b in self.edges):
            raise ValueError("the supplied colors do not satisfy the graph")
        shifts = {i:1+(color<<1) for i,color in zip(self.vertices,colors)}
        for ((a,b),c),index in self.checks.items():
            shifts[index] = 1+2*(colors[a]!=c)+4*(colors[b]!=c)
        for indices,maps in self.interfaces:
            image = projection(maps[0],shifts[indices[0]])
            assert image
            for i,mapping in zip(indices[1:],maps[1:]):
                if i not in shifts:
                    assert mapping==ID2
                    shifts[i] = image
                assert projection(mapping,shifts[i])==image
        return [(side[x],side[x^shifts[i]]) for i,shores in enumerate(self.modules)
                for side in shores for x in range(len(side)) if x<(x^shifts[i])]

    def decode(self,pairs):
        """Recover colors from the reported partners of the zero coordinate at vertex modules."""
        partner = {a:b for pair in pairs for a,b in (pair,pair[::-1])}
        colors = []
        for i in self.vertices:
            A = self.modules[i][0]
            shift = A.index(partner[A[0]])
            if shift not in COLOR_STATES:
                raise ValueError("a proposed chart violates a vertex palette")
            colors.append(shift>>1)
        if any(colors[a]==colors[b] for a,b in self.edges):
            raise ValueError("the chart failed graph-color verification")
        return colors
