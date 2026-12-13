"""A connected reciprocal-exchange limit. All nonbijective cells lie on one shore."""
from collections import Counter
from random import Random

import networkx as nx

from exchanged_latin_blocks_at_the_prism_marker import exchange,ordered_program
from linear_positive_triples_on_a_programmable_prism import linear_marker
from rotation_covers_for_exchanged_latin_prism_colors import recover,RotationCover
from seeded_exact_one_ports import solutions


def guard(variables,cnf,padding,pad_to=None):
    initial = linear_marker(variables,cnf,padding,pad_to=pad_to)
    first = initial.program
    source = first.circuit()
    m = source.variables
    active = {i for i in range(m) if first.default>>i&1}
    order = [sorted((x-1 for x in row),key=lambda x:(x not in active,x!=source.marker-1))
             for row in source.clauses]
    index = next(i for i,row in enumerate(order) if source.marker-1 in row)
    order[0],order[index] = order[index],order[0]
    assert order[0][1]==source.marker-1 and all(row[0] in active for row in order)
    route = {}
    count = Counter()
    for i,row in enumerate(order):
        for k,x in enumerate(row):
            y = m+x,count[x]
            route[i,k],route[y] = y,(i,k)
            count[x] += 1
    assert set(count.values())=={3}
    tags = [(0,1,2)]*m+[(int(v not in active),)*3 for v in range(m)]
    triples = exchange(route,tags)
    default = {9*i+4*j for i in range(2*m) for j in range(3)}
    final = ordered_program(triples,1,default)
    return initial,final,triples


def grouped(triples,marker):
    """Read a positive exact-one instance just from its two rotation types."""
    cells,ports = recover(triples)
    graph = nx.Graph()
    graph.add_edges_from(ports.values())
    assert len(ports)==graph.number_of_edges() and nx.is_connected(graph)
    rows,variables = {},{}
    for i,opts in enumerate(cells):
        if sorted(len(x.wires) for x in opts)==[0,0,3]:
            variables[i] = opts
            continue
        assert all(len(x.wires)==1 for x in opts)
        rows[i] = {}
        for o in opts:
            w, = o.wires
            k, = set(ports[w])-{i}
            rows[i][k] = o
            if marker in o.labels:
                tap = k
    assert len(rows)==len(variables) and sorted(k for r in rows.values() for k in r)==sorted(list(variables)*3)
    return rows,variables,tap


def measured(rows,variables,tap,rng):
    """Tiny control only. Enumerate the grouped choices, not the 3^m phases."""
    for active in solutions(rows.values()):
        labels = []
        for row in rows.values():
            u, = active & set(row)
            labels.extend(row[u].labels)
        multiplicity = 1
        for u,opts in variables.items():
            possibilities = [o for o in opts if bool(o.wires)==(u in active)]
            multiplicity *= len(possibilities)
            labels.extend(rng.choice(possibilities).labels)
        yield int(tap in active),multiplicity,tuple(sorted(labels))


def verify(cnf,expected):
    first,last,triples = guard(1,cnf,1)
    try:
        RotationCover(triples,1)
    except ValueError as e:
        assert str(e)=="too many exceptional cells"
    else:
        raise AssertionError("the polynomial branch limit did not bind")
    rng = Random(715980)
    idx = list(range(len(triples)))
    rng.shuffle(idx)
    data = [tuple((c,7*u+4) for c,u in enumerate(triples[e])) for e in idx]
    rows,variables,tap = grouped(data,idx.index(1))
    m = len(rows)
    mult = 1<<(2*m//3)
    mass = Counter()
    observed = set()
    for marker,c,labels in measured(rows,variables,tap,rng):
        assert c==mult and len(labels)==6*m and marker==int(idx.index(1) in labels)
        assert all(len({data[e][j] for e in labels})==6*m for j in range(3))
        x = sum(1<<idx[e] for e in labels)
        w = last.lift(x)
        assert last.decode(w)==x and marker==(w>>3&1)
        # Recover old names by following the emitted row/column wires after permutation.
        cells,_ = recover(data)
        old = 0
        for k in variables:
            selected, = (t for t in cells[k] if set(t.labels)<=set(labels))
            if selected.wires:
                cell = idx[selected.labels[0]]//9
                old |= 1<<(cell-m)
        input_word = first.decode(old)
        assert marker==(input_word>>(first.source.old.marker-1)&1)
        assert input_word not in observed
        observed.add(input_word)
        mass[marker] += c
    assert (mass[0],mass[1])==(mult,expected*mult)
    print("core cells",2*m,"marker odds before the final common factor",mass[0],mass[1],
          "three-cycle rows",last.program.m)
    return last.program


if __name__=="__main__":
    a = verify(((1,-1),),4)
    b = verify(((1,),(-1,)),0)
    assert a.m==b.m==1458 and a.default==b.default and a.advances(3) and b.advances(3)
    assert a.successor!=b.successor
