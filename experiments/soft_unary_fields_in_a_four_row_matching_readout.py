"""Test finite unary fields on the original raw sites in the matching-explanation law."""

from fractions import Fraction
from itertools import combinations, product

from affine_evidence_on_four_lift_explanations import ExplanationCharts
from check_vertex_covers_in_four_row_explanations import graph_lift_layout
from one_pinned_matching_bit_from_a_graph_join import joined_graph, occurrence_graph


def soft_graph(n, edges, distinguished, copies, root_pairs=4, seed=0):
    received, rows, pins, _, spines = graph_lift_layout(n, edges, seed, copies=copies)
    fields = {names[0]: preferred for names, _, preferred in pins}
    if not 1 <= root_pairs <= len(spines[n]):
        raise ValueError("insufficient distinct root pairs")
    for first, second in spines[n][:root_pairs]:
        fields[first] = fields[second] = 0
    reference, readout = spines[distinguished][0]
    fields[reference] = 0
    assert len(fields) == len(pins) + 2*root_pairs + 1 and readout not in fields
    return received, rows, fields, readout


def compile_soft_readout(clauses, seed=0):
    n, edges = occurrence_graph(clauses)
    copies = n + 8
    vertices, joined_edges, readout = joined_graph(n, edges, copies, copies*len(clauses)-3)
    return soft_graph(vertices, joined_edges, readout, vertices+8, seed=seed)


def prediction(n, edges, distinguished, copies, root_pairs):
    total = selected = Fraction(0)
    for mask in range(1 << n):
        bad = sum(not (mask & ((1 << i) | (1 << j))) for i, j in edges)
        mass = Fraction(193, 536)**(bad*copies)
        total += mass
        if not mask & (1 << distinguished):
            selected += mass
    root_odds = Fraction(16, 65)**root_pairs
    error = (1 + 7*root_odds/(1+root_odds))/9
    return error + (1-2*error)*selected/total


def literal_control(copies, root_pairs, seed):
    edges = [(0, 1)]
    received, rows, fields, readout = soft_graph(2, edges, 0, copies, root_pairs, seed)
    charts = ExplanationCharts(received)
    total = selected = 0
    for rank in range(charts.raw_count):
        word, errors = charts.word_at(rank)
        cost = sum(word[i] != preferred for i, preferred in fields.items())
        mass = 8**(len(fields)-cost)
        total += mass
        selected += mass * (word[readout] == 0)
        if rank % 997 == 0:
            actual = tuple(i for i, row in enumerate(rows)
                           if sum(word[abs(v)] ^ (v < 0) for v in row) % 2 == 0)
            assert actual == errors
            sites = [abs(v) for i in actual for v in rows[i]]
            assert len(sites) == len(set(sites))
    assert Fraction(selected, total) == prediction(2, edges, 0, copies, root_pairs)
    product_mass = 9**len(fields) * 2**(len(received.names)-len(fields))
    assert total * 4**(6*copies*len(edges)) <= product_mass
    return charts.raw_count


def run():
    ratio = Fraction(193, 536)
    totals = [sum(8**(3-sum(a != b for a,b in zip(word,(0,0,1))))
                  for word in product(range(2),repeat=3) if sum(word)%2 == parity)
              for parity in (0,1)]
    assert totals == [193, 536]
    atoms = sum(literal_control(*args) for args in ((1,1,35),(1,2,419),(2,3,77)))
    checks = 0
    for n in range(2,6):
        pairs = list(combinations(range(n),2))
        for flags in range(1,1 << len(pairs)):
            edges = [e for j,e in enumerate(pairs) if flags >> j & 1]
            if len(set(v for e in edges for v in e)) < n:
                continue
            violations = [sum(not mask & ((1<<i)|(1<<j)) for i,j in edges)
                          for mask in range(1 << n)]
            covers = violations.count(0)
            cap = n+8
            relative_bad = sum(ratio**(cap*u) for u in violations if u)/covers
            assert relative_bad < Fraction(1,256)
            checks += 1
    odds = Fraction(16,65)**4
    noise = (1+7*odds/(1+odds))/9
    assert noise < Fraction(1,8)
    yes = noise+(1-2*noise)*(Fraction(1,14)+Fraction(1,256))
    no = Fraction(16,33)-Fraction(1,256)
    assert yes < Fraction(3,16) < Fraction(1,3)-Fraction(1,8)
    assert no > Fraction(15,32) > Fraction(1,3)+Fraction(1,8)
    print(f"{atoms} complete raw matching words, {checks} graph checks, "
          f"parity sums {totals}, root odds {odds}, net flip probability {float(noise):.8f}")


if __name__ == "__main__":
    run()
