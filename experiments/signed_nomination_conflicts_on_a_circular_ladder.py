"""Print received cubic matching requests on a circular ladder with disjoint edge conflicts."""

from collections import defaultdict
from dataclasses import dataclass

import networkx as nx


@dataclass
class Ladder:
    formula: tuple
    graph: nx.Graph
    names: dict
    variables: dict
    clauses: list
    guards: list
    conflicts: dict
    requests: list

    def rail(self, i, side=0):
        n = len(self.graph)//2
        vertices = (i%n+side*n,(i+1)%n+side*n)
        return self.names[tuple(sorted(vertices))]

    def rung(self, i):
        n = len(self.graph)//2
        return self.names[i%n,i%n+n]

    def options(self, first, length):
        if length == 2:
            return self.rung(first),self.rail(first)
        return self.rail(first),self.rung(first+1),self.rail(first+1)


def occurrence_formula(formula):
    """Pair opposite occurrences on the same copy before adding the five-cycle."""
    uses = defaultdict(lambda:[[],[]])
    for j,row in enumerate(formula):
        for k,lit in enumerate(row):
            uses[abs(lit)][int(lit<0)].append((j,k))
    rows = [[0]*len(r) for r in formula]
    copies = {}
    for j,(v,groups) in enumerate(sorted(uses.items())):
        if sum(map(len,groups)) != 5:
            raise ValueError("the unit-charge grouping requires exactly five old occurrences")
        group = tuple(range(5*j+1,5*j+6))
        copies[v] = group
        for sign,positions in enumerate(groups):
            for name,(a,b) in zip(group,positions):
                rows[a][b] = -name if sign else name
    rows = list(map(tuple,rows))
    for group in copies.values():
        rows.extend((-c,group[(j+1)%len(group)]) for j,c in enumerate(group))
    return rows,copies


def prism_requests(formula, *, separate_boundaries=False):
    rows = tuple(map(tuple,formula))
    occurrences = defaultdict(lambda:[[],[]])
    for j,row in enumerate(rows):
        if len(row) not in (2,3) or 0 in row or len(set(map(abs,row))) != len(row):
            raise ValueError("expected proper binary or ternary clauses")
        for k,v in enumerate(row):
            occurrences[abs(v)][int(v < 0)].append((j,k))
    if not occurrences or any(len(group)>2 for v in occurrences.values() for group in v):
        raise ValueError("each signed literal may occur at most twice")
    lengths = [2]*len(occurrences)+[len(row) for row in rows]
    guard_width = 5 if separate_boundaries else 3
    columns = sum(lengths)+guard_width*len(lengths)
    extend_last = columns % 2
    columns += extend_last
    graph = nx.circular_ladder_graph(columns)
    names = {e:i for i,e in enumerate(sorted(tuple(sorted(p)) for p in graph.edges),1)}
    nx.set_edge_attributes(graph,names,"name")
    requests = [tuple(sorted(graph[v][w]["name"] for w in graph[v])) for v in sorted(graph)]
    enc = Ladder(rows,graph,names,{},[],[],{},requests)
    starts = []
    i = 0
    pairs = []
    for j,length in enumerate(lengths):
        starts.append(i)
        i += length
        h = guard_width+int(j == len(lengths)-1 and extend_last)
        enc.guards.append((i,h))
        left,right = i-1,i+h-1
        for seam in (left,right):
            pairs.append((enc.rail(seam),enc.rail(seam,1)))
        pairs.extend(((enc.rail(i),enc.rail(i+1,1)),(enc.rail(i,1),enc.rail(i+1))))
        if separate_boundaries:
            pairs.extend(((enc.rail(right-2),enc.rail(right-1,1)),(enc.rail(right-2,1),enc.rail(right-1))))
        i += h
    assert i == columns
    variables = sorted(occurrences)
    enc.variables = dict(zip(variables,starts))
    enc.clauses = list(zip(starts[len(variables):],map(len,rows),strict=True))
    for v,groups in occurrences.items():
        i = enc.variables[v]
        for ports,group in zip(((enc.rung(i),enc.rung(i+1)),(enc.rail(i),enc.rail(i,1))),groups):
            for e,(j,k) in zip(ports,group):
                pairs.append((e,enc.options(*enc.clauses[j])[k]))
    assert len({e for pair in pairs for e in pair}) == 2*len(pairs)
    for y,(a,b) in enumerate(pairs,len(names)+1):
        enc.conflicts[y] = a,b
        requests.append((a,b,y))
    return enc


def extend_prism(enc, word):
    selected = {enc.rung(i) for i in range(len(enc.graph)//2)}
    def dimer(i):
        selected.difference_update((enc.rung(i),enc.rung(i+1)))
        selected.update((enc.rail(i),enc.rail(i,1)))
    for v,i in enc.variables.items():
        if word[v]:
            dimer(i)
    for (i,length),row in zip(enc.clauses,enc.formula):
        k = next((k for k,v in enumerate(row) if word[abs(v)] ^ (v < 0)),0)
        if length == 2 and k == 1 or length == 3 and k == 0:
            dimer(i)
        elif length == 3 and k == 2:
            dimer(i+1)
    full = {e:int(e in selected) for e in enc.names.values()}
    for y,(a,b) in enc.conflicts.items():
        full[y] = 1 ^ full[a] ^ full[b]
    return full


def read_prism(enc, word):
    """Read valid variables and take the majority of nominations at the others."""
    def valid(i,length):
        if any(word[enc.rail(j,s)] for j in (i-1,i+length-1) for s in (0,1)):
            return False
        return all(word[enc.rung(j)]+word[enc.rail(j-1,s)]+word[enc.rail(j,s)] == 1
                   for j in range(i,i+length) for s in (0,1))

    votes = defaultdict(list)
    for (i,length),row in zip(enc.clauses,enc.formula):
        if valid(i,length):
            k, = (k for k,v in enumerate(enc.options(i,length)) if word[v])
            lit = row[k]
            votes[abs(lit)].append(int(lit > 0))
    return {v:word[enc.rail(i)] if valid(i,2) else int(2*sum(votes[v])>len(votes[v]))
            for v,i in enc.variables.items()}


def read_occurrences(formula, cloned, copies, word):
    """Retain each common phase, otherwise minimize lost true occurrences."""
    votes = defaultdict(lambda:[0,0])
    for old,row in zip(formula,cloned):
        for lit,c in zip(old,row):
            if word[abs(c)] ^ (c < 0):
                votes[abs(lit)][int(lit>0)] += 1
    return {v:word[group[0]] if len({word[c] for c in group}) == 1 else int(votes[v][1]>votes[v][0])
            for v,group in copies.items()}
