"""Check loss preservation when a cycle of relay packets joins the calibrated diamonds."""

from itertools import combinations, product

from four_class_fano_cells import sharing_components
from high_load_fano_ports import PrintedSharing, diamond_gadgets, input_fails
from shared_fano_nae_exteriors import fails, wire_packets


def relayed_diamond_rows(variables, clauses, seed=None):
    diamonds = list(diamond_gadgets(variables, clauses))
    if not diamonds:
        raise ValueError("At least one clause is needed for the cycle")
    joins = [edge for _, edges in diamonds for edge in edges]
    for i, (tips, _) in enumerate(diamonds):
        relay = (2*variables+i, 4)
        next_tips, _ = diamonds[(i+1) % len(diamonds)]
        joins.extend(((tips[1], relay, 1), (relay, next_tips[0], 1)))
    return wire_packets(2*variables+len(diamonds), joins, seed)


def check_graph(model, variables, clauses):
    import networkx as nx

    part, = sharing_components(model)
    graph = nx.Graph((j.left, j.right) for j in part)
    assert nx.is_biconnected(graph)
    assert len(graph) == 5*clauses and graph.number_of_edges() == 7*clauses
    assert len({v for j in part for v in (j.u, j.v)}) == variables+clauses
    assert len(model.rows) == 228*(2*variables+clauses)


def lift_and_score(model, variables, clauses, bits):
    roots = {}
    for i, bit in enumerate(bits):
        root, shift = model.dsu.root(137*(2*i)+9)
        roots[root] = bit ^ shift
    for i, clause in enumerate(clauses):
        root, shift = model.dsu.root(137*(2*variables+i)+5)
        roots[root] = bits[abs(clause[0])-1] ^ shift
    assert len(roots) == variables+len(clauses)
    word, flow_cost = model.complete(roots)
    return flow_cost, sum(fails(row, word) for row in model.rows)


def controls():
    fano = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 8), 2)})
    examples = [((1, -2, 3),), ((1, -2, 3), (-2, 3, 1)), fano]
    checked = row_scores = scrambled = 0
    for clauses in examples:
        variables = len({abs(lit) for row in clauses for lit in row})
        model = PrintedSharing(relayed_diamond_rows(variables, clauses))
        check_graph(model, variables, len(clauses))
        minimum = len(clauses)
        for bits in product(range(2), repeat=variables):
            cost = sum(input_fails(c, bits) for c in clauses)
            assert lift_and_score(model, variables, clauses, bits) == (cost, cost)
            minimum = min(minimum, cost)
            checked += 1
            row_scores += len(model.rows)
        if clauses == fano:
            assert minimum == 1
            continue
        for seed in (17, 91):
            model = PrintedSharing(relayed_diamond_rows(variables, clauses, seed))
            check_graph(model, variables, len(clauses))
            roots = sorted({v for j in model.joins for v in (j.u, j.v)})
            costs = []
            for bits in product(range(2), repeat=len(roots)-1):
                word, flow_cost = model.complete(dict(zip(roots, (0, *bits))))
                assert sum(fails(row, word) for row in model.rows) == flow_cost
                costs.append(flow_cost)
                row_scores += len(model.rows)
                scrambled += 1
            assert min(costs) == minimum
    print(f"{checked} logical words, {scrambled} scrambled complementary assignments, "
          f"{row_scores} literal row scores; the relayed Fano plane has minimum one.")


if __name__ == "__main__":
    controls()
