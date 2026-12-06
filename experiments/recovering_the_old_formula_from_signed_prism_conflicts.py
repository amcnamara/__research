"""Decode the old proper-five SAT clauses from the numbered five-column prism."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

from complete_folded_prices_from_three_bipartite_horn_matchings import (
    complete_matching_word, connected_raw_copies, received_matching_labels,
)
from odd_right_characters_from_recovered_signed_sat_domains import numbered_domain_character_word
from pair_projections_of_matchings_on_signed_horn_requests import received_matching_graph
from signed_nomination_conflicts_on_a_circular_ladder import Ladder, extend_prism, occurrence_formula, prism_requests


@dataclass
class DecodedPrism:
    original: tuple
    copies: dict
    prism: Ladder

    def extend(self,word):
        signals = {c:word[v] for v,group in self.copies.items() for c in group}
        return extend_prism(self.prism,signals)


def rail_cycles(graph):
    mates = {}
    for a,b in graph.edges:
        count = sum(graph.has_edge(x,y) for x in graph[a] if x!=b for y in graph[b] if y!=a)
        if count == 2:
            if a in mates or b in mates:
                return None
            mates[a],mates[b] = b,a
        elif count != 1:
            return None
    if set(mates) != set(graph):
        return None
    start = min(graph)
    cycle = [start]
    seen = {start}
    current = min(set(graph[start])-{mates[start]})
    while current != start:
        if current in seen:
            return None
        seen.add(current)
        previous = cycle[-1]
        cycle.append(current)
        options = set(graph[current])-{mates[current],previous}
        if len(options)!=1:
            return None
        current, = options
    other = [mates[v] for v in cycle]
    if len(cycle)*2!=len(graph) or seen.intersection(other):
        return None
    if not all(graph.has_edge(v,other[i-1]) for i,v in enumerate(other)):
        return None
    return cycle,other


def read_frame(graph,conflicts,first,second,m):
    n = len(first)
    partner = {v:w for a,b in conflicts.values() for v,w in ((a,b),(b,a))}
    def rail(top,i):
        return graph[top[i%n]][top[(i+1)%n]]["name"]
    marks = {i for i in range(n) if partner.get(rail(first,i)) == rail(second,i)}
    triples = {(i+1)%n for i in marks if (i+3)%n in marks and (i+1)%n not in marks and (i+2)%n not in marks}
    beginnings = [i for i in triples if (i-8)%n not in triples]
    if len(triples)!=m or len(beginnings)!=1:
        return None
    origin = (beginnings[0]-21*m)%n
    upper = first[origin:]+first[:origin]
    lower = second[origin:]+second[:origin]
    names = {}
    for i in range(n):
        j = (i+1)%n
        names[i,i+n] = graph[upper[i]][lower[i]]["name"]
        for side,cycle in enumerate((upper,lower)):
            names[tuple(sorted((i+side*n,j+side*n)))] = graph[cycle[i]][cycle[j]]["name"]
    variables = {c+1:7*c for c in range(3*m)}
    clauses = [(21*m+8*j,3) for j in range(m)]+[(29*m+7*j,2) for j in range(3*m)]
    shell = Ladder((),graph,names,variables,clauses,[],conflicts,[])
    literals = {}
    for c,i in variables.items():
        for p in (shell.rung(i),shell.rung(i+1)):
            literals[p] = c
        for p in (shell.rail(i),shell.rail(i,1)):
            literals[p] = -c
    cloned = []
    for i,length in clauses:
        options = shell.options(i,length)
        if any(partner.get(e) not in literals for e in options):
            return None
        cloned.append(tuple(literals[partner[e]] for e in options))

    # The last 3m binary rows join five separately named copies of each old bit.
    # Rebuilding the signed clone list checks both these identifications and the grouping of opposite occurrences.
    def collapse(lit):
        return (1+(abs(lit)-1)//5)*(1 if lit>0 else -1)
    original = tuple(tuple(collapse(v) for v in row) for row in cloned[:m])
    if any(len(set(map(abs,row)))!=3 for row in original):
        return None
    uses = Counter(abs(v) for row in original for v in row)
    if set(uses.values())!={5} or len(uses)*5!=3*m:
        return None
    expected,copies = occurrence_formula(original)
    if expected != cloned:
        return None
    template = prism_requests(cloned,separate_boundaries=True)
    relabel = {e:names[ends] for ends,e in template.names.items()}
    actual = {frozenset(p) for p in conflicts.values()}
    predicted = {frozenset((relabel[a],relabel[b])) for a,b in template.conflicts.values()}
    if actual != predicted:
        return None
    shell.formula = tuple(cloned)
    return DecodedPrism(original,copies,shell)


def read_prism_source(price):
    received = received_matching_graph(price)
    if received is None:
        return None
    graph,conflicts = received
    m,residue = divmod(len(graph),100)
    if residue or not m or m%5 or len(conflicts)!=51*m:
        return None
    cycles = rail_cycles(graph)
    if cycles is None:
        return None
    for first,second in (cycles,cycles[::-1]):
        for direction in (1,-1):
            result = read_frame(graph,conflicts,first[::direction],second[::direction],m)
            if result is not None:
                return result
    return None


def independent_majority_word(rows):
    """Pin a large independent set to its majority and derandomize the remaining sites."""
    neighbors = defaultdict(set)
    incident = defaultdict(list)
    occurrence = Counter()
    for row in rows:
        for a,b in combinations(map(abs,row),2):
            neighbors[a].add(b)
            neighbors[b].add(a)
        for lit in row:
            incident[abs(lit)].append(row)
            occurrence[lit] += 1
    color = {}
    classes = defaultdict(list)
    for v in sorted(neighbors):
        used = {color[w] for w in neighbors[v] if w in color}
        c = next(c for c in range(len(used)+1) if c not in used)
        color[v] = c
        classes[c].append(v)
    group = max(classes.values(),key=len)
    word = {v:int(occurrence[v]>occurrence[-v]) for v in group}
    for v in sorted(incident):
        if v in word:
            continue
        prices = []
        for bit in (0,1):
            word[v] = bit
            score = 0
            for row in incident[v]:
                assigned = [word[abs(lit)] ^ (lit<0) for lit in row if abs(lit) in word]
                if not any(assigned):
                    score += 1 << len(assigned)
            prices.append(score)
        word[v] = int(prices[1]<prices[0])
    return word


def prism_center_word(price,record=None, *, choose=independent_majority_word):
    decoded = read_prism_source(price)
    if decoded is None:
        return None
    word = choose(decoded.original)
    logical = decoded.extend(word)
    lost = sum(not any(word[abs(v)] ^ (v<0) for v in row) for row in decoded.original)
    selected = {v for v,b in logical.items() if b}
    weight = sum(price.weights[v] for v in selected)
    assert weight == price.request_total+2*lost
    if record is not None:
        record.update(old_clauses=len(decoded.original),old_sites=len(word),old_word=word,old_loss=lost)
    return {v:b ^ (v in selected) for v,b in price.baseline.items()},lost,weight


def prism_raw_center(rows):
    center = {}
    for copy in connected_raw_copies(tuple(rows)):
        bits,_ = received_matching_labels(copy,prism_center_word)
        center.update(bits)
    return center


def numbered_prism_word(printed,repetitions, *, shared=False):
    if shared:
        return numbered_domain_character_word(printed,repetitions,prism_raw_center)
    return complete_matching_word(printed,prism_center_word)
