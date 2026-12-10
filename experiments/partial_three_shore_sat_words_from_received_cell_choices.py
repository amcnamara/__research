"""Restore local three-shore choices from named pair multiplicities and price a deficient matching."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

import networkx as nx

from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets


@dataclass
class LocalChoice:
    triples: frozenset
    arrivals: tuple


@dataclass
class RecoveredCells:
    model: RainbowSource
    graph: nx.Graph
    options: dict
    mates: dict
    endpoints: dict


def cell_owners(triples):
    doubled = set()
    for a,b in combinations(range(3),2):
        pair = defaultdict(list)
        for e,t in enumerate(triples):
            pair[t[a],t[b]].append(e)
        for group in pair.values():
            if len(group)==2:
                doubled.update(group)
            elif len(group)>2:
                raise ValueError("a pair occurs more than twice")
    anchors = nx.Graph()
    for e in sorted(doubled):
        for s,v in enumerate(triples[e]):
            anchors.add_edge((3,e),(s,v))
    owner = {}
    for block,part in enumerate(nx.connected_components(anchors)):
        if len(part)!=44 or sum(s==3 for s,_ in part)!=18 or sum(s==2 for s,_ in part)!=9:
            raise ValueError("the anchor component is outside the certified cell")
        owner.update({v:block for s,v in part if s==2})
    if set(owner)!={t[2] for t in triples}:
        raise ValueError("a third-shore name has no anchor")
    return [owner[t[2]] for t in triples]


def local_choices(triples, edges, endpoints):
    """List the one-per-third-site words compatible with independently free incoming bits."""
    interior = set(edges)
    groups = list(buckets(triples,edges,2).values())
    if len(groups)!=9 or len(edges)!=27 or len(endpoints)!=18:
        raise ValueError("the received cell has unexpected element counts")
    compulsory = 0
    foreign = {}
    touches = defaultdict(int)
    for i,(site,ids) in enumerate(sorted(endpoints.items())):
        incoming = set(ids)-interior
        if len(incoming)>1:
            raise ValueError("two arrivals share an element")
        if incoming:
            foreign[i] = (incoming.pop(),site)
        else:
            compulsory |= 1 << i
        for e in set(ids)&interior:
            touches[e] |= 1 << i
    # Reject early when the remaining third-site groups cannot cover a compulsory endpoint.
    remaining = [0]*(len(groups)+1)
    for i in reversed(range(len(groups))):
        remaining[i] = remaining[i+1]
        for e in groups[i]:
            remaining[i] |= touches[e]
    answers = []
    def visit(i,used,choice):
        if compulsory & ~(used|remaining[i]):
            return
        if i==len(groups):
            incoming = tuple(v for bit,v in foreign.items() if not (used>>bit & 1))
            answers.append(LocalChoice(frozenset(choice),incoming))
            return
        for e in groups[i]:
            if not touches[e]&used:
                visit(i+1, used|touches[e], (*choice,e))
    visit(0,0,())
    if (len(answers)!=3 or set().union(*(r.triples for r in answers))!=interior
            or any(len(r.triples)!=9 for r in answers)):
        raise ValueError("the local choices do not partition the 27 indexed triples")
    if any(len(r.arrivals)!=2 or {site[0] for _,site in r.arrivals}!={0,1} for r in answers):
        raise ValueError("a layer must request one arrival on each rare shore")
    if Counter(pair for r in answers for pair in r.arrivals)!=Counter(foreign.values()):
        raise ValueError("an incoming bit belongs to more than one local option")
    return answers


def recover_cell_choices(received):
    model = RainbowSource(received)
    triples = model.triples
    owners = cell_owners(triples)
    local_edges = defaultdict(list)
    for e,block in enumerate(owners):
        local_edges[block].append(e)
    endpoint = {}
    internal = defaultdict(dict)
    for s in (0,1):
        for v,ids in buckets(triples,range(len(triples)),s).items():
            block,votes = Counter(owners[e] for e in ids).most_common(1)[0]
            if votes<2:
                raise ValueError("a rare element has no majority cell")
            endpoint[s,v] = tuple(ids)
            internal[block][s,v] = tuple(ids)
    options = {}
    owner_option = {}
    for block,edges in local_edges.items():
        for i,r in enumerate(local_choices(triples,edges,internal[block])):
            options[block,i] = r
            owner_option.update({e:(block,i) for e in r.triples})
    links = nx.Graph()
    links.add_nodes_from(options)
    for tag,r in options.items():
        for e,_ in r.arrivals:
            links.add_edge(tag,owner_option[e])
    graph = nx.Graph()
    graph.add_nodes_from(local_edges)
    mates = {}
    for group in nx.connected_components(links):
        if len(group)!=2:
            raise ValueError("a requested option does not have exactly one mate")
        a,b = sorted(group)
        if a[0]==b[0] or graph.has_edge(a[0],b[0]):
            raise ValueError("the local options do not give a simple logical edge")
        graph.add_edge(a[0],b[0])
        mates[a[0],b[0]],mates[b[0],a[0]] = a,b
    if any(d!=3 for _,d in graph.degree()):
        raise ValueError("the named logical graph must be cubic")
    return RecoveredCells(model,graph,options,mates,endpoint)


@dataclass
class PartialWord:
    cells: RecoveredCells
    deficiency: int
    packing: set
    layer_selection: set
    layer_word: dict
    layer_labels: dict
    selected: set
    word: dict
    labels: dict
    histogram: tuple


def partial_matching_word(received):
    cells = recover_cell_choices(received)
    matching = nx.max_weight_matching(cells.graph,maxcardinality=True)
    return word_for_cell_matching(cells, matching)


def word_for_cell_matching(cells, matching):
    """Backtrace an acquired maximum cell matching to an old word and legal labels."""
    model = cells.model
    choices = {}
    for u,v in matching:
        choices[u] = cells.options[cells.mates[u,v]]
        choices[v] = cells.options[cells.mates[v,u]]
    packing = set().union(*(r.triples for r in choices.values()))
    unmatched = set(cells.graph)-choices.keys()
    repairs = {}
    for u in sorted(unmatched):
        for v in sorted(cells.graph[u]):
            candidate = cells.options[cells.mates[u,v]]
            rows = [site for _,site in candidate.arrivals]
            together = set(cells.endpoints[rows[0]]) & set(cells.endpoints[rows[1]])
            if together:
                choices[u] = candidate
                for site in rows:
                    repairs[site] = min(together)
                break
        else:
            raise ValueError("no local choice pairs both lost rare rows at a single name")
    layer_selection = set().union(*(r.triples for r in choices.values()))
    layer_word = model.old_word(layer_selection,pay=False)
    layer_labels = {scope:local_word(scope,layer_word) for scope in model.source.labels.allowed}
    rare = [core.sites[mask.bit_length()-1] for core,(mask,_) in zip(model.source.cores,model.local,strict=True)]
    for site,e in repairs.items():
        scope = tuple(sorted(rare[j] for j in cells.endpoints[site]))
        layer_labels[scope] ^= 1 << scope.index(rare[e])
    layer_hist, majority, failures = model.source.labels.consensus(layer_labels)
    deficit = len(unmatched)
    if len(packing)!=model.q-9*deficit or any(len({model.triples[e][j] for e in packing})!=len(packing)
                                             for j in range(3)):
        raise ValueError("the acquired empty-cell choice is not the claimed partial matching")
    if failures!=2*deficit or majority!=layer_word or layer_hist!=(len(layer_word)-deficit,0,deficit):
        raise ValueError("the one-layer word or its grouped repair has the wrong price")
    selected = layer_selection | set(repairs.values())
    word = model.old_word(selected,pay=False)
    labels = model.source.labels.nearest_labels(word)
    histogram, majority, failures = model.source.labels.consensus(labels)
    if (len(selected)!=model.q+deficit or failures!=deficit or majority!=word
            or histogram!=(len(word)-deficit,deficit,0)):
        raise ValueError("the additional triples did not pay one majority row each")
    return PartialWord(cells,deficit,packing,layer_selection,layer_word,layer_labels,
                       selected,word,labels,histogram)
