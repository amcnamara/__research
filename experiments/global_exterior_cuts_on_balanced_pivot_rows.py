"""Find a certified signed exterior cut and score both original words after pivot repair."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx
from sympy import Matrix

from active_pivot_cut_certificate import propagate
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from joint_pivot_bias_and_exterior_gram import opposition
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from source_ground_certificates import is_psd


@dataclass
class CutResult:
    word: dict
    costs: tuple
    wrong: int
    method: str
    eigenvalue: int | None


def shifted(matrix, value):
    return [[(value if i == j else 0) - a for j,a in enumerate(row)] for i,row in enumerate(matrix)]


def certified_cut(sites, weights):
    """Maximize the signed Ising sum when balance or a flat simple leading eigenspace certifies it."""
    graph = nx.Graph()
    graph.add_nodes_from(sites)
    graph.add_edges_from(pair for pair, weight in weights.items() if weight)
    balanced = {}
    for component in nx.connected_components(graph):
        constraints = [(u,v,int(weights[min(u,v),max(u,v)] < 0)) for u,v in graph.subgraph(component).edges()]
        assignment = propagate(component,constraints)
        if assignment is None:
            break
        balanced.update(assignment)
    else:
        return balanced, "balanced signed sums", None

    index = {v:i for i,v in enumerate(sites)}
    matrix = [[0]*len(sites) for _ in sites]
    for (u,v),weight in weights.items():
        i,j = index[u],index[v]
        matrix[i][j] = matrix[j][i] = weight
    lower = 0
    upper = max(sum(map(abs,row)) for row in matrix)
    while lower < upper:
        mid = (lower+upper)//2
        if is_psd(shifted(matrix,mid)):
            upper = mid
        else:
            lower = mid+1
    # A flat sign eigenvector has an integral eigenvalue at every coordinate.
    kernel = Matrix(shifted(matrix,lower)).to_DM().nullspace().to_Matrix()
    if kernel.rows != 1:
        return None
    coordinates = list(kernel.row(0))
    if not coordinates[0] or any(abs(a) != abs(coordinates[0]) for a in coordinates):
        return None
    return {v:1 if a < 0 else 0 for v,a in zip(sites,coordinates)}, "flat leading eigenvector", lower


def score_cut(rows, exterior):
    best = None
    costs = []
    for flip in (0,1):
        cut = {site:bit^flip for site,bit in exterior.items()}
        word = optimal_word(rows,cut)
        score = loss(rows,word)
        if not costs or score < min(costs):
            best = word
        costs.append(score)
    return best, tuple(costs)


def global_word(rows, designation=None):
    groups = role_rows(rows,designation)
    received = [row for group in groups.values() for row in group]
    weights = Counter()
    for _,a,b in received:
        pair = tuple(sorted((abs(a),abs(b))))
        weights[pair] += 1-2*opposition(a,b)
    sites = sorted({v for pair in weights for v in pair})
    decision = certified_cut(sites,weights)
    if decision is None:
        return None
    exterior, method, eigenvalue = decision
    wrong = sum(exterior[abs(a)] ^ exterior[abs(b)] ^ opposition(a,b) for _,a,b in received)
    word, costs = score_cut(received,exterior)
    if 4*min(costs) > wrong:
        raise ArithmeticError("the optimized complements exceeded the original four-word bound")
    return CutResult(word,costs,wrong,method,eigenvalue)


def global_printed_word(printed, designated_names=None):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    pivots = None if designated_names is None else {v for v,a in mapping.items() if abs(a) in designated_names}
    if designated_names is not None and len(pivots) != len(designated_names):
        raise ValueError("unrecognized received pivot")
    result = global_word(source,pivots)
    if result is None:
        return None
    actual = _physical_word(printed,source,decorated,mapping,result.word,min(result.costs))
    return actual, result


class GroupedCycleLift:
    """Slot permutations for the 60-site cycle with fifteen copies of each matching per repeat."""

    def __init__(self, repeats, sheets, rng=None):
        if repeats < 1 or sheets < 1:
            raise ValueError("positive numbers of repeats and sheets are required")
        self.repeats = repeats
        self.sheets = sheets
        self.stars = 30*repeats
        self.pivots = self.stars*sheets
        ordered = list(range(sheets))
        self.slots = [[rng.sample(ordered,sheets) if rng is not None else ordered.copy()
                       for _ in range(60)] for _ in range(self.stars)]

    def edge(self, star, sheet, row):
        first = (2*row + star//(15*self.repeats)) % 60
        second = (first+1) % 60
        return tuple(self.pivots + 1 + base*self.sheets + self.slots[star][base][sheet]
                     for base in (first,second))

    def switch(self, star, slot, sheet, donor):
        values = self.slots[star][slot]
        values[sheet],values[donor] = values[donor],values[sheet]

    def raise_girth(self, cutoff):
        incidence, edge_type, mates = nx.Graph(), {}, {}
        for star in range(self.stars):
            for sheet in range(self.sheets):
                p = 1+star*self.sheets+sheet
                for r in range(30):
                    a,b = self.edge(star,sheet,r)
                    for x,y in ((a,b),(b,a)):
                        kind = star,(x-self.pivots-1)//self.sheets
                        incidence.add_edge(p,x)
                        edge_type[p,x] = kind
                        mates[p,kind] = y
        _, changes = repair_incidence_lift(incidence,edge_type,mates,cutoff)
        for p,x,donor,_,_,_ in changes:
            star,sheet = divmod(p-1,self.sheets)
            slot = (x-self.pivots-1)//self.sheets
            self.switch(star,slot,sheet,(donor-1)%self.sheets)
        return len(changes)

    def sheet_bit(self, site):
        base = (site-self.pivots-1)//self.sheets
        return (base % 2) if base < 30 else 0

    def signing(self, kind, rng, swaps=()):
        """Return signed old rows and their specified perfect word, including any chosen paired edits."""
        if kind not in ("positive","failing","reoriented","weak"):
            raise ValueError("unknown signing")
        if kind == "weak" and self.repeats % 256:
            raise ValueError("the weakly biased signing needs complete batches of 256")
        swaps = set(swaps)
        if kind == "positive" and swaps:
            raise ValueError("paired edits use the near-odd signing")
        if any(not 1 <= p <= self.pivots or not 0 <= j < 8 for p,j in swaps):
            raise ValueError("unknown pivot-sign swap")
        rows, plant = [], {}
        for star in range(self.stars):
            batch = (star//15)%256
            count = 3 if kind == "positive" else 7
            false = 3
            if kind == "weak":
                count = 7 if batch < 130 else 8
                false = 3 if batch < 65 else 4
            for sheet in range(self.sheets):
                p = 1 + star*self.sheets+sheet
                z = plant[p] = rng.randrange(2)
                pivot_bits = rng.sample([0]*15+[1]*15,30)
                group = []
                positive_edges = [[],[]]
                for r in range(30):
                    a,b = self.edge(star,sheet,r)
                    x,y = self.sheet_bit(a),self.sheet_bit(b)
                    layer = x ^ y
                    slot = (r-star) % 15
                    wrong = slot < count
                    if kind == "positive":
                        plant[a] = plant[b] = 0
                        n = pivot_bits[r]
                        sa = int(n == z) if wrong else rng.randrange(2)
                    else:
                        plant[a],plant[b] = x,y
                        n = z ^ layer ^ wrong
                        if wrong:
                            sa = int(kind == "reoriented" or slot >= false)
                        else:
                            positive_edges[layer].append(r)
                            sa = 1^x if layer else rng.randrange(2)
                    sb = sa ^ (not wrong)
                    group.append([(-p if n else p), (-a if sa else a), (-b if sb else b)])
                if kind != "positive":
                    if count == 8 and (p,7) in swaps:
                        raise ValueError("there are seven available sign swaps at an eight-reversal pivot")
                    for j,(u,v) in enumerate(zip(*positive_edges)):
                        if (p,j) in swaps:
                            group[u][0] *= -1
                            group[v][0] *= -1
                rows.extend(tuple(row) for row in group)
        return rows, plant


def short_cycle_components(incidence, cutoff):
    """Return vertex sets of separated short cycles; reject intersecting or neighboring ones."""
    marked = set()
    for u,v in list(incidence.edges()):
        attributes = dict(incidence[u][v])
        incidence.remove_edge(u,v)
        try:
            if v in nx.single_source_shortest_path_length(incidence,u,cutoff-1):
                marked.update((u,v))
        finally:
            incidence.add_edge(u,v,**attributes)
    induced = incidence.subgraph(marked)
    if any(d != 2 for _,d in induced.degree()):
        raise ValueError("short cycles are not separated")
    components = list(nx.connected_components(induced))
    if any(len(c) > cutoff for c in components):
        raise ValueError("marked vertices do not form separate short cycles")
    return components


def repair_incidence_lift(incidence, edge_type, mate, cutoff):
    """Rewire disjoint pairs of same-type incidences, preserving each paired exterior quotient.

    Each edge is given in star-to-site order. mate[star, type] names the exterior
    site on the other port of that row. The input graph is copied.
    """
    graph = incidence.copy()
    cycles = short_cycle_components(graph,cutoff)
    if not cycles:
        return graph, []
    protected = set.union(*cycles)
    reserve = set(nx.multi_source_dijkstra_path_length(graph,protected,cutoff=2,weight=None))
    donor_lists = {}
    for edge,kind in edge_type.items():
        donor_lists.setdefault(kind,[]).append(edge)
    changes = []
    used = set()
    for cycle in cycles:
        source = next(edge for edge in edge_type if edge[0] in cycle and edge[1] in cycle)
        u,x = source
        kind = edge_type[source]
        a = mate[u,kind]
        if used.intersection((u,x,a)):
            raise ValueError("source supports overlap")
        forbidden = set(nx.multi_source_dijkstra_path_length(graph,protected | used,cutoff=cutoff+4,weight=None))
        for v,y in donor_lists[kind]:
            b = mate[v,kind]
            if not ({v,y,b} & (reserve | forbidden)) and graph.has_edge(v,y):
                break
        else:
            raise ValueError("no distant donor for this slot")
        graph.remove_edges_from(((u,x),(v,y)))
        graph.add_edges_from(((u,y),(v,x)))
        changes.append((u,x,v,y,a,b))
        used.update((u,x,v,y,a,b))
    return graph, changes
