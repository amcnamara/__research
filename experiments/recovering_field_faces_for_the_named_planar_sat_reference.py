"""Acquire a minimum cover of the induced fields on a received plane SAT spin graph."""

from collections import defaultdict
from functools import lru_cache

import networkx as nx

from planar_cold_responses_on_hidden_sixty_site_stars import PlanePairLaw, pair
from planar_ordinary_sat_reference_with_separated_pinned_components import AbsolutePlaneSpins, BufferedBundleWords


def plane_faces(graph):
    """Face boundaries of one computed embedding, including a singleton component."""
    ok,embedding = nx.check_planarity(graph)
    if not ok:
        raise ValueError("the surviving pair interactions are nonplanar")
    seen = set()
    faces = [frozenset(embedding.traverse_face(a,b,seen)) for a,b in embedding.edges if (a,b) not in seen]
    return tuple(faces or (frozenset(graph),))


def minimum_field_cover(faces, fields, *, limit=None):
    """Return original face indices. Dominance and planar incidence bound the branching by eleven."""
    fields = frozenset(fields)
    if limit is not None and (type(limit) is not int or limit<0):
        raise ValueError("the face budget must be a nonnegative integer")
    if not fields <= frozenset().union(*faces):
        raise ValueError("a field has no incident face in the embedding")
    if not fields:
        return ()

    @lru_cache(None)
    def choices(need):
        candidates = sorted(((i,face&need) for i,face in enumerate(faces)),
                            key=lambda item:(-len(item[1]),item[0]))
        maximal = []
        incident = {v:[] for v in need}
        for i,cover in candidates:
            if not cover or any(cover<=old for old in maximal):
                continue
            maximal.append(cover)
            for v in cover:
                incident[v].append((i,cover))
        pivot = min(need,key=lambda v:(len(incident[v]),v))
        if len(incident[pivot])>11:
            raise ValueError("the supplied face incidences violate the planar bound")
        return incident[pivot],len(candidates[0][1])

    largest = max(len(face&fields) for face in faces)
    lower = (len(fields)+largest-1)//largest
    upper = min(len(fields),len(faces))
    if limit is not None:
        upper = min(upper,limit)
    for k in range(lower,upper+1):
        todo = [(fields,())]
        visited = set()
        while todo:
            need,path = todo.pop()
            if not need:
                return path
            left = k-len(path)
            if not left or (need,left) in visited:
                continue
            visited.add((need,left))
            options,biggest = choices(need)
            if biggest*left>=len(need):
                todo.extend((need-cover,path+(i,)) for i,cover in reversed(options))
    raise ValueError("the minimum field cover exceeds the supplied budget")


class FaceBufferedReference(BufferedBundleWords):
    """Eliminate physical pins, cover the actual fields, and reuse the exact named lift."""

    def __init__(self, fibers, frame, weight, *, face_limit=None):
        super().__init__(fibers,frame,weight)
        counts = defaultdict(lambda:[0,0])
        for scope, target in self.signed_scopes:
            for v in scope:
                target ^= self.absolute.get(v,0)
            free_scope = tuple(v for v in scope if v in self.pivots)
            counts[free_scope][target] += 1
        a,d = self.weight.numerator,self.weight.denominator
        pairs,fields = {},{}
        for scope,(c0,c1) in counts.items():
            even,odd = d**c0*a**c1,a**c0*d**c1
            if not scope or even==odd:
                self.scalar *= even
            elif len(scope)==1:
                fields[scope[0]] = (even,odd)
            elif len(scope)==2:
                pairs[pair(*scope)] = (even,odd)
            else:
                raise ValueError("a nonconstant surviving row has more than two free groups")
        graph = nx.Graph()
        graph.add_nodes_from(self.pivots)
        graph.add_edges_from(pairs)
        fixed = {}
        self.covers = []
        for component in nx.connected_components(graph):
            faces = plane_faces(graph.subgraph(component))
            needed = set(component)&fields.keys()
            chosen = minimum_field_cover(faces,needed,limit=face_limit)
            self.covers.append(tuple(faces[i] for i in chosen))
            for i in chosen:
                ghost = -len(fixed)-1
                fixed[ghost] = 0
                here = needed & faces[i]
                for v in sorted(here):
                    pairs[ghost,v] = fields[v]
                needed -= here
            if needed:
                raise ArithmeticError("a selected cover missed a field")
        law = PlanePairLaw(pairs,(),vertices=graph.nodes)
        law.factors = pairs
        self.spins = AbsolutePlaneSpins(law,fixed)


def face_reference(fibers, frame, weight, rng):
    return FaceBufferedReference(fibers,frame,weight).draw(rng)
