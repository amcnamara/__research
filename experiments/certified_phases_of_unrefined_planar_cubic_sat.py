"""A parsimonious planar phase contraction for original signed cubic exact-one rows."""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt

import networkx as nx
from networkx.algorithms.planar_drawing import triangulate_embedding

from curvature_forests_for_refined_exact_one_loss import PlanePhase
from exact_one_on_triangular_refinements import incidence_index


def layered_decomposition(graph):
    """Width at most ceil(sqrt(n))+3 ceil(sqrt(n))-1 on connected simple plane graphs."""
    size = len(graph)
    if size<=2:
        tree = nx.Graph()
        tree.add_node(0,bag=frozenset(graph))
        return tree
    planar,embedding = nx.check_planarity(graph)
    if not planar or not nx.is_connected(graph):
        raise ValueError("expected a connected planar residual")
    embedding,_ = triangulate_embedding(embedding)
    augmented = nx.Graph(embedding.edges)
    root = next(iter(graph))
    father = dict(nx.bfs_predecessors(augmented,root))
    paths = {root:(root,)}
    for v,p in father.items():
        paths[v] = paths[p]+(v,)
    faces,side,seen = [],{},set()
    for a,b in embedding.edges:
        if (a,b) in seen:
            continue
        face = embedding.traverse_face(a,b,seen)
        assert len(face)==3
        for i,v in enumerate(face):
            side[v,face[(i+1)%3]] = len(faces)
        faces.append(face)
    dual_tree = nx.Graph()
    dual_tree.add_nodes_from(range(len(faces)))
    for u,v in augmented.edges:
        if father.get(u)!=v and father.get(v)!=u:
            dual_tree.add_edge(side[u,v],side[v,u])
    assert nx.is_tree(dual_tree)
    path_bags = [set().union(*(paths[v] for v in f)) for f in faces]
    width = isqrt(size-1)+1
    slabs = [[] for _ in range(width)]
    for v,path in paths.items():
        slabs[(len(path)-1)%width].append(v)
    thin = frozenset(min(slabs,key=len))
    result = nx.Graph()
    result.add_node(-1,bag=thin)
    for i,part in enumerate(nx.connected_components(augmented.subgraph(set(graph)-thin))):
        for j,bag in enumerate(path_bags):
            result.add_node((i,j),bag=thin|(part & bag))
        result.add_edges_from(((i,a),(i,b)) for a,b in dual_tree.edges)
        result.add_edge(-1,(i,0))
    return result


def elimination_order(tree):
    root = next(iter(tree))
    parent = dict(nx.bfs_predecessors(tree,root))
    order = []
    for v in reversed(list(parent)):
        order.extend(sorted(tree.nodes[v]['bag']-tree.nodes[parent[v]]['bag']))
    order.extend(sorted(tree.nodes[root]['bag']))
    return order


def choose_order(graph):
    if len(graph)<=2:
        return list(graph)
    width,tree = nx.approximation.treewidth_min_fill_in(graph)
    k = isqrt(len(graph)-1)+1
    if width <= 4*k-1:
        bags = nx.convert_node_labels_to_integers(tree,label_attribute='bag')
        return elimination_order(bags)
    return elimination_order(layered_decomposition(graph))


class PhaseKernel:
    def __init__(self,rows):
        self.rows = tuple(tuple(r) for r in rows)
        positive = tuple(tuple(abs(lit)-1 for lit in row) for row in self.rows)
        self.plane = plane = PlanePhase(positive,simple_dual=False)
        self.n = n = plane.m
        incident = incidence_index(positive)
        negatives = Counter(-lit-1 for row in self.rows for lit in row if lit<0)
        self.gauge = [negatives[b]>=2 for b in range(n)]
        signs = {(n+j,abs(lit)-1):int((lit<0)^self.gauge[abs(lit)-1])
                 for j,row in enumerate(self.rows) for lit in row}
        self.minority = sum(signs.values())
        clean = {j for j,row in enumerate(positive) if not any(signs[n+j,b] for b in row)}
        certified = plane.certified_corners(clean)
        good = {b for b,js in incident.items() if certified[b]>=2 and set(js)<=clean}
        self.uncovered = n-len(good)
        self.squares = sum(len(f)==4 for f in plane.faces)
        eq = nx.Graph()
        eq.add_nodes_from(range(n,2*n))
        for w,b,t in plane.links:
            if b in good:
                eq.add_edge(w,b,from_white=t)
        self.component,self.offset = {},{}
        self.inconsistent = False
        self.domains = {}
        for start in eq:
            if start in self.component:
                continue
            c = len(self.domains)
            self.domains[c] = range(3)
            self.component[start],self.offset[start] = c,0
            queue = [start]
            for v in queue:
                for u,edge in eq[v].items():
                    delta = edge['from_white']*(1 if v>=n else -1)
                    wanted = (self.offset[v]+delta)%3
                    if u not in self.component:
                        self.component[u],self.offset[u] = c,wanted
                        queue.append(u)
                    elif self.offset[u]!=wanted:
                        self.inconsistent = True
        self.phase_count = len(self.domains)
        self.graph = nx.Graph()
        self.graph.add_nodes_from(self.domains)
        self.choice = {}
        for b in range(n):
            if b in good:
                c = self.component[b]
                table = [int((state+self.offset[b])%3==0)^self.gauge[b] for state in self.domains[c]]
            else:
                c = len(self.domains)
                self.domains[c] = range(2)
                table = [state^self.gauge[b] for state in self.domains[c]]
                self.graph.add_node(c)
            self.choice[b] = c,table
        self.conditions = defaultdict(list)
        for w,b,t in plane.links:
            if b not in good:
                c,z = self.component[w],self.choice[b][0]
                self.graph.add_edge(c,z)
                self.conditions[c,z].append(((self.offset[w]+t)%3,signs[w,b]))
        assert self.phase_count<=1+2*self.uncovered
        assert nx.is_connected(self.graph) and nx.check_planarity(self.graph)[0]

    def raw_word(self,states):
        bits = tuple(table[states[c]] for c,table in self.choice.values())
        if not all(sum(bits[abs(lit)-1]^(lit<0) for lit in row)==1 for row in self.rows):
            raise ValueError("state does not satisfy the received rows")
        return bits

    def solve(self,weights=None,modulus=None,witness=False,order=None,*,allowed=None):
        """Sum original site activities. A separate unweighted nonnegative sum can return a witness."""
        if witness and (weights is not None or modulus is not None):
            raise ValueError("use unweighted integer support when reconstructing a witness")
        if self.inconsistent:
            return 0,None,0
        if weights is None:
            weights = [(1,1)]*self.n
        if len(weights)!=self.n:
            raise ValueError("expected one activity pair per raw variable")
        if allowed is not None:
            if len(allowed)!=self.n or any(len(mask)!=2 or any(x not in (0,1) for x in mask)
                                           for mask in allowed):
                raise ValueError("expected a binary domain mask for every raw variable")
            weights=[(a*keep[0],b*keep[1]) for (a,b),keep in zip(weights,allowed)]
        def reduce(value):
            return value if modulus is None else value%modulus
        unary = {c:[1]*len(dom) for c,dom in self.domains.items()}
        for b,(c,table) in self.choice.items():
            for val,bit in enumerate(table):
                unary[c][val] = reduce(unary[c][val]*weights[b][bit])
        factors = [((c,),{(j,):x for j,x in enumerate(values)}) for c,values in unary.items()]
        for (c,z),rules in self.conditions.items():
            tab = {(a,b):int(all((b^sgn)==int((a+t)%3==0) for t,sgn in rules))
                   for a,b in product(self.domains[c],self.domains[z])}
            factors.append(((c,z),tab))
        if order is None:
            order = choose_order(self.graph)
        trace = []
        max_neighbors = 0
        for v in order:
            live = [(scope,data) for scope,data in factors if v in scope]
            factors = [(scope,data) for scope,data in factors if v not in scope]
            outer = tuple(sorted(set().union(*(scope for scope,_ in live))-{v}))
            max_neighbors = max(max_neighbors,len(outer))
            columns = dict(zip(outer+(v,),range(len(outer)+1)))
            live = [(tuple(columns[x] for x in scope),data) for scope,data in live]
            tab,chosen = {},{}
            for fixed in product(*(self.domains[x] for x in outer)):
                total = 0
                for val in self.domains[v]:
                    entry = fixed+(val,)
                    mass = 1
                    for axes,data in live:
                        mass = reduce(mass*data[tuple(entry[j] for j in axes)])
                        if not mass:
                            break
                    total = reduce(total+mass)
                    if witness and mass:
                        chosen[fixed] = val
                tab[fixed] = total
            factors.append((outer,tab))
            if witness:
                trace.append((v,outer,chosen))
        weight = 1
        for axes,data in factors:
            assert not axes
            weight = reduce(weight*data[()])
        states = {}
        if witness and weight:
            for v,axes,chosen in reversed(trace):
                states[v] = chosen[tuple(states[x] for x in axes)]
        return weight,self.raw_word(states) if states else None,max_neighbors


def physical_kernel(rows,names):
    from balanced_incidence_projective_packing import signed_incidence
    from signed_degree_factor_prediction import UnsupportedPackets

    instance = signed_incidence(tuple(rows),tuple(names))
    if instance is None:
        return None,None
    if instance.size!=len(instance.rows):
        raise UnsupportedPackets("expected a cubic logical core")
    try:
        return instance,PhaseKernel(instance.rows)
    except ValueError as exc:
        raise UnsupportedPackets("expected a connected plane cubic core") from exc


def phase_core_score(rows,names,weights,prime):
    from projective_edge_bases_for_planar_packets import physical_activity_products

    instance,kernel = physical_kernel(rows,names)
    if instance is None:
        return 0
    pairs,scale = physical_activity_products(instance.readout,weights,prime)
    fields = [pairs[j] for j in range(1,instance.size+1)]
    return scale*kernel.solve(fields,prime)[0]%prime


def phase_core_witness(rows,names):
    instance,kernel = physical_kernel(rows,names)
    if instance is None:
        return None
    _,bits,_ = kernel.solve(witness=True)
    if bits is None:
        return None
    return {v:(bits[col-1] if col else 0)^flip for v,(col,flip) in instance.readout.items()}


def phase_padded_score(rows,weights,prime):
    from projective_edge_bases_for_planar_packets import signed_padded_score

    return signed_padded_score(rows,weights,prime,phase_core_score)
