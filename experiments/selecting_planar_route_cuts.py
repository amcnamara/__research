"""Finite checks on actual plane duals, star bundles, and prescribed menus."""

from collections import defaultdict
from itertools import combinations, product
from random import Random


class Forest:
    def __init__(self, vertices):
        self.parent = {v:v for v in vertices}

    def root(self, v):
        while v != self.parent[v]:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, a, b):
        a,b = self.root(a),self.root(b)
        if a == b:
            return False
        self.parent[a] = b
        return True


def tree(vertices, edges):
    components = Forest(vertices)
    return len(edges) == len(vertices)-1 and all(components.join(a,b) for a,b in edges)


def tetrahedron():
    return [tuple(f) for f in combinations(range(4),3)]


def insert(faces, face, new):
    faces.remove(tuple(sorted(face)))
    faces.extend(tuple(sorted((a,b,new))) for a,b in combinations(face,2))


class Triangulation:
    def __init__(self, faces):
        self.faces = faces
        self.incident = defaultdict(list)
        for i,face in enumerate(faces):
            for u,v in combinations(sorted(face),2):
                self.incident[u,v].append(i)
        self.n = max(max(f) for f in faces)+1
        assert len(faces) == 2*self.n-4 and all(len(v)==2 for v in self.incident.values())

    def bichromatic(self, red):
        return all(len({red >> v & 1 for v in f}) == 2 for f in self.faces)

    def route(self, red):
        # Read the actual primal cycle independently of the anchor projection.
        arcs = [[] for _ in self.faces]
        for (u,v),(a,b) in self.incident.items():
            if (red >> u ^ red >> v) & 1:
                arcs[a].append(b)
                arcs[b].append(a)
        if any(len(adj) != 2 for adj in arcs):
            return False
        seen = {0}
        stack = [0]
        while stack:
            for v in arcs[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return len(seen) == len(arcs)

    def project(self, red):
        vertices = [v for v in range(self.n) if red >> v & 1]
        dsu = Forest(vertices)
        for u,v in self.incident:
            if red >> u & red >> v & 1 and not dsu.join(u,v):
                return None
        anchors = {dsu.root(v) for v in vertices}
        choices = {}
        for u in range(self.n):
            if red >> u & 1:
                continue
            if not self.bichromatic(red | (1 << u)):
                continue
            neighbors = [v for v in vertices if tuple(sorted((u,v))) in self.incident]
            ports = [dsu.root(v) for v in neighbors]
            if len(set(ports)) == len(ports):
                choices[u] = [(ports[0],v) for v in ports[1:]]
        return anchors,choices


def barycentric(cycles):
    n = max(max(c) for c in cycles)+1
    edges = sorted({tuple(sorted((v,c[(j+1)%len(c)]))) for c in cycles for j,v in enumerate(c)})
    names = {e:i+n for i,e in enumerate(edges)}
    faces = []
    for j,c in enumerate(cycles,n+len(edges)):
        for i,u in enumerate(c):
            v = c[(i+1)%len(c)]
            e = names[tuple(sorted((u,v)))]
            faces.extend((tuple(sorted((u,e,j))),tuple(sorted((v,e,j)))))
    return Triangulation(faces),names,n


def projection_control():
    rnd = Random(915)
    cases = routes = adjacent = 0
    graphs = []
    for n in range(4,10):
        faces = tetrahedron()
        for v in range(4,n):
            insert(faces,rnd.choice(faces),v)
        graphs.append((Triangulation(faces),None))
    # All edge and all triangular face centers are independently eligible in
    # this initial labeling. Adjacent options are excluded by graphic dependence.
    tri,_,n = barycentric(tetrahedron())
    graphs.append((tri,(1 << n)-1))
    for g,fixed in graphs:
        full = (1 << g.n)-1
        for red in range(full+1) if fixed is None else [fixed]:
            if not g.bichromatic(red):
                continue
            projected = g.project(red)
            if projected:
                anchors,opts = projected
                adjacent += sum(u in opts and v in opts for u,v in g.incident)
            blue = full ^ red
            flips = blue
            while True:
                possible = projected is not None and not any(flips >> v & 1 and v not in opts
                                                            for v in range(g.n))
                if possible:
                    possible = tree(anchors,[e for v,es in opts.items() if flips >> v & 1 for e in es])
                assert possible == g.route(red|flips)
                cases += 1
                routes += possible
                if not flips:
                    break
                flips = (flips-1) & blue
    assert adjacent and routes
    return cases,routes,adjacent


def menu_control():
    rng = Random(81)
    total = trees = 0
    for _ in range(32):
        anchors = set(range(4))
        def edge():
            return tuple(sorted(rng.sample(range(4),2)))
        bundle = (edge(),edge())
        menus = [[edge(),None,edge()],[edge(),edge()]]
        direct = set()
        for take,a,b in product(range(2),range(3),range(2)):
            used = [e for e in (menus[0][a],menus[1][b]) if e is not None]
            if take:
                used.extend(bundle)
            if tree(anchors,used):
                direct.add((take,a,b))
        graph = list(bundle)
        pairs = [(0,1)]
        leaf_options = []
        for i,menu in enumerate(menus):
            leaf_ids = []
            for option in menu:
                chooser = len(graph)
                graph.append((0,4+i))
                leaf_ids.append(chooser)
                if option is not None:
                    pairs.append((chooser,len(graph)))
                    graph.append(option)
            leaf_options.append(leaf_ids)
        via_gadget = set()
        for chosen in combinations(range(len(graph)),5):
            ids = set(chosen)
            if all((i in ids) == (j in ids) for i,j in pairs) and tree(set(range(6)),[graph[j] for j in ids]):
                a,b = [next(i for i,id_ in enumerate(opts) if id_ in ids) for opts in leaf_options]
                via_gadget.add((int(0 in ids),a,b))
            total += 1
        assert direct == via_gadget
        trees += len(direct)
    return total,trees


def grid_control():
    side = 5
    def v(i,j):
        return side*i+j
    cycles = [(v(i,j),v(i+1,j),v(i+1,j+1),v(i,j+1)) for i in range(side-1) for j in range(side-1)]
    boundary = ([v(0,j) for j in range(side)] + [v(i,side-1) for i in range(1,side)] +
                [v(side-1,j) for j in reversed(range(side-1))]+[v(i,0) for i in reversed(range(1,side-1))])
    tri,edges,n = barycentric([*cycles,boundary])
    chosen = [(v(i,j),v(i,j+1)) for i in range(side) for j in range(side-1)]
    chosen += [(v(i,0),v(i+1,0)) for i in range(side-1)]
    red = (1 << n)-1
    route = red | sum(1 << edges[e] for e in chosen)
    assert tri.route(route) and not tri.route(red)
    return tri,red,route


def pocket(faces, boundary, start):
    a,b,c = boundary
    u,v,w,d,e,f,g,k = range(start,start+8)
    history = [((a,b,c),u),((a,c,u),v),((c,u,v),w),
               ((v,w,u),d),((v,u,d),e),((u,d,e),f),((v,d,e),g),((w,u,d),k)]
    for face,new in history:
        insert(faces,face,new)
    return history,({v,w,f,g,k},{u,d,e})


def extend(word, history):
    for face,new in history:
        ones = sum(word >> x & 1 for x in face)
        assert ones in (1,2)
        if ones == 1:
            word |= 1 << new
    return word


def pocket_control(tri,baseline,old_route):
    faces = tetrahedron()
    original = Triangulation(faces.copy())
    history,(r,b) = pocket(faces,(0,1,2),4)
    patched = Triangulation(faces)
    init = 3 | sum(1 << i for i in r)
    routes = [x for x in range(1 << patched.n) if patched.route(x)]
    assert routes and {x & 15 for x in routes} == {x for x in range(16) if original.route(x)}
    for x in routes:
        assert any(not (x >> i & 1) for i in r) and any(x >> i & 1 for i in b)
        assert extend(x & 15,history) == x
    assert patched.bichromatic(init)
    faces = tri.faces.copy()
    baseline ^= (1 << tri.n)-1  # Every original flag now has two red sites.
    guards = []
    n = tri.n
    for face in tri.faces:
        a,b = [v for v in face if baseline >> v & 1]
        c, = [v for v in face if not baseline >> v & 1]
        history,pins = pocket(faces,(a,b,c),n)
        baseline |= sum(1 << i for i in pins[0])
        old_route = extend(old_route,history)
        n += 8
        guards.append(pins)
    patched = Triangulation(faces)
    assert patched.route(old_route) and patched.bichromatic(baseline)
    assert sum(len(r|b) for r,b in guards) == len(set.union(*[r|b for r,b in guards]))
    for r,b in guards:
        assert all(baseline >> i & 1 for i in r) and not any(baseline >> i & 1 for i in b)
        assert any(not (old_route >> i & 1) for i in r) and any(old_route >> i & 1 for i in b)
    return len(routes),len(guards),len(patched.faces)


if __name__ == "__main__":
    cases,routes,adjacent = projection_control()
    print(f"{cases} one-sided color choices, {routes} Hamiltonian outputs, {adjacent} adjacent option pairs.")
    candidates,menus = menu_control()
    print(f"{candidates} candidate parity-gadget trees, {menus} compatible menu outcomes.")
    grid,initial,route = grid_control()
    small,pockets,primal_size = pocket_control(grid,initial,route)
    print(f"{len(grid.faces)}-vertex cubic grid dual, {small} tetrahedral oriented route lifts, "
          f"{pockets} disjoint pockets on {primal_size} cubic vertices.")
