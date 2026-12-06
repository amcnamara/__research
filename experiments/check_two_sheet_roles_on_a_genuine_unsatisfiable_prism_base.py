"""Control the earlier mask-invariant center and the acquired typed words on a signed cover."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word
from two_point_clause_roles_on_the_received_signed_sat_prism import signed_clause_types, two_point_roles


def proper_five_base():
    # Columns of M_{3,2,3}, Zhang--Peitl--Szeider, Appendix A.3, followed by the regularization.
    minimal = ((-3,-4,-5),(-2,-4,-7),(-1,-6,-7),(-2,-4,7),(-1,-6,7),(-3,-5,6),
               (-2,4,5),(-1,3,6),(2,-3,5),(1,4,-5),(1,2,3))
    rows = list(minimal)
    rows[3] = (-2,-4,9)
    rows[5] = (-3,-5,8)
    rows.extend(((-8,6,9),(-8,6,-9),(-9,7,8),(-9,7,-8)))
    assert set(Counter(abs(v) for r in rows for v in r).values())=={5}
    return tuple(rows)


def two_sheet_rows(base,modes):
    rows = []
    types = signed_clause_types(base)
    for row,t in zip(base,types,strict=True):
        for sheet in (0,1):
            lifted = []
            for j,lit in enumerate(row):
                delta = 0 if j==0 else modes[t]>>(j-1)&1
                name = 2*(abs(lit)-1)+1+(sheet^delta^(lit<0))
                lifted.append(-name if lit<0 else name)
            rows.append(tuple(lifted))
    return tuple(rows)


def occurrence_graph(rows):
    graph = nx.Graph()
    for j,row in enumerate(rows,1):
        graph.add_edges_from((-j,abs(v)) for v in row)
    return graph


def connected_cover(base,modes,layers,seed):
    double = two_sheet_rows(base,modes)
    graph = occurrence_graph(double)
    assert nx.is_connected(graph)
    # Any nonbridge incidence can join successive layers without changing a literal's planted phase.
    cycle = nx.cycle_basis(graph)[0]
    row_id,site = sorted(cycle[:2])
    join = -row_id-1
    rng = Random(seed)
    names = {}
    for old in sorted({abs(v) for r in base for v in r}):
        perm = list(range(2*layers))
        rng.shuffle(perm)
        for layer in range(layers):
            for sheet in (0,1):
                names[layer,2*old-1+sheet] = 2*layers*(old-1)+1+perm[2*layer+sheet]
    rows = []
    for layer in range(layers):
        for j,row in enumerate(double):
            renamed = []
            for lit in row:
                tag = (layer+int(j==join and abs(lit)==site))%layers
                name = names[tag,abs(lit)]
                renamed.append(-name if lit<0 else name)
            rows.append(tuple(renamed))
    rng.shuffle(rows)
    assert nx.is_connected(occurrence_graph(rows))
    return tuple(rows)


def find_modes(base):
    types = sorted(set(signed_clause_types(base)))
    rng = Random(525173)
    for _ in range(256):
        modes = {t:rng.randrange(1,4) for t in types}
        double = two_sheet_rows(base,modes)
        if all(fixed_opposition(double,*slots) is None for slots in combinations(range(3),2)):
            return modes
    raise AssertionError("no fixture separated the constant literal patterns")


def fixed_opposition(rows,i,j):
    graph = nx.Graph()
    for row in rows:
        a,b = row[i],row[j]
        parity = 1^(a<0)^(b<0)
        if graph.has_edge(abs(a),abs(b)) and graph[abs(a)][abs(b)]["parity"]!=parity:
            return None
        graph.add_edge(abs(a),abs(b),parity=parity)
    word = {}
    for part in nx.connected_components(graph):
        root = min(part)
        word[root] = 0
        for a,b in nx.bfs_edges(graph,root):
            word[b] = word[a]^graph[a][b]["parity"]
    if any(word[a]^word[b]!=e for a,b,e in graph.edges.data("parity")):
        return None
    return word


def all_word_losses(rows):
    variables = sorted({abs(v) for r in rows for v in r})
    return Counter(loss(rows,dict(zip(variables,bits,strict=True))) for bits in product((0,1),repeat=len(variables)))


def fiber_tests():
    base = proper_five_base()
    distribution = all_word_losses(base)
    assert sum(distribution.values())==512 and min(distribution)==1
    center = independent_majority_word(base)
    assert loss(base,center)==1
    modes = find_modes(base)
    results = []
    for k in (1,3,5,17,31):
        rows = connected_cover(base,modes,k,77316+k)
        previous = independent_majority_word(rows)
        assert all(bit==center[(v-1)//(2*k)+1] for v,bit in previous.items())
        record = {}
        good = two_point_roles(rows,record=record)
        assert good is not None and loss(rows,good)==0
        assert two_point_roles(rows,types=[0]*len(rows)) is None
        assert all(fixed_opposition(rows,*slots) is None for slots in combinations(range(3),2))
        assert loss(rows,previous)==2*k
        # Change every old gauge independently. The canonical signatures and their solution survive.
        rng = Random(525171+k)
        flips = {v:rng.randrange(2) for v in previous}
        switched = [tuple(-lit if flips[abs(lit)] else lit for lit in r) for r in rows]
        other = two_point_roles(switched)
        assert other is not None and loss(switched,other)==0
        results.append((k,len(rows),record["types"],record["trials"],record["equations"],loss(rows,previous)))
    hostile = tuple(literal_row((1,2,3),h) for h in (0,1,2,3,4))
    assert two_point_roles(hostile) is None and loss(hostile,independent_majority_word(hostile))==0
    return modes,sorted(distribution.items()),results


if __name__=="__main__":
    print("Unsatisfiable proper-five base, recovered phase constraints, row scores",fiber_tests(),flush=True)
