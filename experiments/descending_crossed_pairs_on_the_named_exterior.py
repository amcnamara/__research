"""Recover two-site signs from four-site marks and return a scored ordinary word."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from packing_extreme_pivot_profiles import H0
from polarizing_a_subset_of_the_named_pivots import quarter_tails
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


FOUR_SITE = Fraction(1564232384641751,4323455642275676160)
MAX_WRONG = (Fraction(3,32)-(H0-FOUR_SITE))/(2*FOUR_SITE)


def complete_biclique_labels(graph, charge):
    """Try each anchor row and round every remaining row by its measured majority."""
    left,right = nx.algorithms.bipartite.sets(graph)
    if graph.number_of_edges()!=len(left)*len(right):
        raise ValueError("the marked pair graph must be complete bipartite")
    left,right = sorted(left),sorted(right)
    table = [[charge[tuple(sorted((v,w)))] for w in right] for v in left]
    best = None
    for anchor in table:
        errors = [sum(a!=b for a,b in zip(row,anchor)) for row in table]
        labels = [int(2*e>len(right)) for e in errors]
        missed = sum(min(e,len(right)-e) for e in errors)
        if best is None or missed<best[0]:
            best = missed,dict(zip(left,labels)) | dict(zip(right,anchor))
    return best[1]


def received_pair_map(groups, marked):
    """Use equality of marked occurrence sets to identify disjoint pairs of site names."""
    incidence = defaultdict(list)
    edges = {}
    for p,star in groups.items():
        marked_scopes = {tuple(sorted(edge)) for edge in marked[p]}
        pair = tuple(row for row in star if tuple(sorted(abs(v) for v in row[1:])) in marked_scopes)
        if len(pair)!=2 or pair[0][0]*pair[1][0]>=0:
            raise ValueError("a mark must identify two rows of opposite pivot signs")
        edges[p] = pair
        for row in pair:
            for v in row[1:]:
                incidence[abs(v)].append(p)
    classes = defaultdict(list)
    for site,stars in incidence.items():
        classes[tuple(sorted(stars))].append(site)
    if any(len(group)!=2 for group in classes.values()):
        raise ValueError("the marked occurrence classes must form pairs")
    root = {v:min(group) for group in classes.values() for v in group}
    charge = {}
    for p,(a,b) in edges.items():
        roots = tuple(sorted(root[abs(v)] for v in a[1:]))
        if roots[0]==roots[1] or roots!=tuple(sorted(root[abs(v)] for v in b[1:])) or roots in charge:
            raise ValueError("each comparison must cross its own two distinct site pairs")
        counts = Counter(root.get(abs(v),abs(v)) for row in groups[p] for v in row[1:])
        if len(counts)!=58 or any(counts[v]!=2 for v in roots):
            raise ValueError("the 56 other positions need independent seed names at this pivot")
        charge[roots] = sum(v<0 for row in (a,b) for v in row)%2
    return edges,root,charge


def choose_pair_phases(groups, marks, supplied=None):
    edges,root,charge = received_pair_map(groups,marks)
    graph = nx.Graph()
    graph.add_edges_from(charge)
    if supplied is not None:
        if set(supplied)!=set(graph) or any(x not in (0,1) for x in supplied.values()):
            raise ValueError("supply one bit per recovered pair representative")
        labels = supplied
    else:
        labels = {}
        for nodes in nx.connected_components(graph):
            component = graph.subgraph(nodes)
            trial = {min(nodes):0}
            for a,b in nx.bfs_edges(component,min(nodes)):
                trial[b] = trial[a]^charge[tuple(sorted((a,b)))]
            if any(trial[a]^trial[b]!=charge[tuple(sorted((a,b)))] for a,b in component.edges):
                if not nx.is_bipartite(component):
                    raise ValueError("an inconsistent component needs supplied labels or a complete bipartite graph")
                trial = complete_biclique_labels(component,charge)
            labels.update(trial)
    wrong = sum((labels[a]^labels[b])!=target for (a,b),target in charge.items())
    choices = []
    for switch in (0,1):
        base = {v:(labels[r]^switch) if v!=r else 0 for v,r in root.items()}
        hits = 0
        for a,b in edges.values():
            corners = [sorted((root[abs(v)],(v<0)^base[abs(v)]) for v in row[1:]) for row in (a,b)]
            hits += corners[0]==corners[1]
        choices.append((hits,base))
    assert sum(x[0] for x in choices)==wrong
    collisions,base = min(choices,key=lambda x:x[0])
    return collisions,wrong,edges,root,base


def available_marks(model):
    """Select candidate layers from the received exterior connected components."""
    span = []
    for rows in model.by_component.values():
        if len(rows)==len(model.pivots):
            at = {abs(row[0]):row for row in rows}
            if at.keys()==model.pivots:
                span.append(at)
    for left,right in combinations(span,2):
        if all(left[p][0]*right[p][0]<0 for p in model.pivots):
            yield {p:tuple(tuple(sorted(abs(v) for v in row[1:])) for row in (left[p],right[p]))
                   for p in model.pivots}


@lru_cache(maxsize=8192)
def integer_minimum(pos,neg):
    return sum(x*y for x,y in zip(quarter_tails(pos),quarter_tails(neg)))


class CrossedPairLaw:
    denominator = 4**31

    def __init__(self,model,pair_choice):
        self.model = model
        self.collisions,self.wrong,marked,root,base = pair_choice
        self.roots = {}
        self.bits = {}
        self.affected = defaultdict(set)
        self.banks = defaultdict(lambda:([],[]))
        flags = {}
        for row in model.rows:
            p = abs(row[0])
            for v in map(abs,row[1:]):
                self.roots[v] = root.get(v,v)
                self.bits[v] = base.get(v,0)
                self.affected[self.roots[v]].add(p)
            flag = tuple(sorted((self.roots[abs(v)],self.bits[abs(v)]^(v<0)) for v in row[1:]))
            if row in marked[p]:
                flags[row] = flag
            else:
                self.banks[p][row[0]<0].append(flag)
        self.special = {}
        for p,rows in marked.items():
            pos,neg = sorted(rows,key=lambda row:row[0]<0)
            a,b = flags[pos],flags[neg]
            self.special[p] = a,b,(a if a==b else None)
        self.mean = (H0-FOUR_SITE+4*FOUR_SITE*Fraction(self.collisions,len(marked)))*len(model.rows)

    def price(self,p,fixed):
        def quarters(flag):
            if flag is None:
                return 0
            unknown = 0
            for root,value in flag:
                if root not in fixed:
                    unknown += 1
                elif fixed[root]!=value:
                    return 0
            return 4>>unknown
        pos,neg = [tuple(sorted(quarters(flag) for flag in side)) for side in self.banks[p]]
        a,b,both = map(quarters,self.special[p])
        prices = [integer_minimum(tuple(sorted(pos+(i,))),tuple(sorted(neg+(j,))))
                  for i,j in ((0,0),(4,0),(0,4),(4,4))]
        return sum(w*t for w,t in zip((4-a-b+both,a-both,b-both,both),prices))

    def word(self):
        fixed = {}
        initial = sum(self.price(p,fixed) for p in self.banks)
        if initial!=self.mean*self.denominator:
            raise ArithmeticError("the joint corner price differs from the analytic mean")
        for r,pivots in sorted(self.affected.items()):
            costs = []
            for b in (0,1):
                fixed[r] = b
                costs.append(sum(self.price(p,fixed) for p in pivots))
            fixed[r] = int(costs[1]<costs[0])
        exterior = {v:self.bits[v]^fixed[r] for v,r in self.roots.items()}
        word = optimal_word(self.model.rows,exterior)
        score = sum(all(word[abs(v)]==(v<0) for v in row) for row in self.model.rows)
        if score>self.mean or score*self.denominator!=sum(self.price(p,fixed) for p in self.banks):
            raise ArithmeticError("the conditional score differs from the printed clause loss")
        return score,word


def crossed_pair_word(rows,marks=None,pair_labels=None):
    if pair_labels is not None and marks is None:
        raise ValueError("externally supplied pair labels require their marked rows")
    model = ExteriorComponents(rows)
    groups = defaultdict(list)
    for row in model.rows:
        groups[abs(row[0])].append(row)
    best = None
    for candidate in ([marks] if marks is not None else available_marks(model)):
        try:
            choice = choose_pair_phases(groups,candidate,pair_labels)
        except ValueError:
            if marks is not None:
                raise
            continue
        if best is None or choice[:2]<best[:2]:
            best = choice
        if best[0]==0:
            break
    if best is None:
        raise ValueError("no comparable pair of exterior components was identified")
    law = CrossedPairLaw(model,best)
    score,word = law.word()
    return score,word,law


def physical_crossed_pair_word(printed):
    printed = tuple(map(tuple,printed))
    rows,decorated,mapping = recover_printed_junctions(printed)
    score,word,law = crossed_pair_word(rows)
    return score,_physical_word(printed,rows,decorated,mapping,word,score),law
