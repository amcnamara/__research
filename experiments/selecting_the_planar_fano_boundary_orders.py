"""Minimize reversal-invariant costs at degree-four vertices of a planar graph."""

from functools import cache
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def cyclic_order(items):
    vals = tuple(items)
    i = vals.index(min(vals))
    vals = vals[i:] + vals[:i]
    return min(vals, (vals[0], *reversed(vals[1:])))


def four_orders(items):
    return sorted({cyclic_order(order) for order in permutations(items)})


def signed_cell_errors(table, roots):
    from four_class_fano_cells import coefficient, sign

    pair = {frozenset((a, b)): coefficient(table, (i, j))
            for (i, a), (j, b) in combinations(enumerate(roots), 2)}
    q = coefficient(table, range(4))
    costs = {}
    for order in four_orders(roots):
        a, b, c, d = order
        u, v = pair[frozenset((a, c))], pair[frozenset((b, d))]
        costs[order] = q - sign(u*v)*min(abs(u), abs(v))
    return costs


def cell_costs(table, roots):
    return {order: abs(error) for order, error in signed_cell_errors(table, roots).items()}


class RotationOracle:
    """Test a partial choice of unoriented cyclic orders. Vertex IDs are integers."""

    def __init__(self, graph):
        import networkx as nx

        planar, self.embedding = nx.check_planarity(graph)
        if not planar:
            raise ValueError("The incidence graph is nonplanar")
        self.blocks = [graph.subgraph(nodes).copy() for nodes in nx.biconnected_components(graph)]
        self.incident = {v: [] for v in graph}
        for block in self.blocks:
            for v in block:
                self.incident[v].append(frozenset(block[v]))
        self._query = cache(self._test)

    def test(self, choices):
        return self._query(tuple(sorted(choices.items())))

    @staticmethod
    def expanded(block, fixed):
        import networkx as nx

        graph = nx.Graph()
        for v, order in fixed.items():
            rim = [(v, u) for u in order]
            graph.add_edges_from(zip(rim, rim[1:]+rim[:1]))
            graph.add_edges_from((v, port) for port in rim)
        for u, v in block.edges():
            a = (u, v) if u in fixed else u
            b = (v, u) if v in fixed else v
            graph.add_edge(a, b)
        return graph

    def _test(self, items):
        import networkx as nx

        noncut = {}
        for v, order in items:
            parts = self.incident[v]
            if len(parts) == 1:
                noncut[v] = order
            elif len(parts) == 2 and len(parts[0]) == len(parts[1]) == 2:
                if frozenset((order[0], order[2])) in parts:
                    return False
        for block in self.blocks:
            fixed = {v: noncut[v] for v in block if v in noncut}
            if not fixed:
                continue
            if not nx.check_planarity(self.expanded(block, fixed))[0]:
                return False
        return True

    def recover(self, choices):
        import networkx as nx

        parts = {v: [] for v in self.incident}
        for block in self.blocks:
            fixed = {v: choices[v] for v in block if v in choices and len(self.incident[v]) == 1}
            ok, embedding = nx.check_planarity(self.expanded(block, fixed))
            if not ok:
                raise ValueError("An expanded block is nonplanar")
            for v in block:
                corners = embedding.neighbors_cw_order(v)
                if v in fixed:
                    order = [port[1] for port in corners]
                else:
                    order = [port[0] if isinstance(port, tuple) else port for port in corners]
                parts[v].append(order)
        rotation = {}
        for v, fragments in parts.items():
            if v not in choices or len(fragments) == 1:
                rotation[v] = [w for fragment in fragments for w in fragment]
                continue
            # Only one block of a scored articulation can have three darts.
            # Two darts have the same cyclic order in both orientations.
            for trial in (choices[v], tuple(reversed(choices[v]))):
                good = True
                for fragment in fragments:
                    restricted = [w for w in trial if w in fragment]
                    start = restricted.index(fragment[0])
                    if restricted[start:]+restricted[:start] != fragment:
                        good = False
                        break
                if good:
                    rotation[v] = list(trial)
                    break
            else:
                raise ValueError("The articulation rotation disagrees with its blocks")
        result = nx.PlanarEmbedding()
        result.add_nodes_from(rotation)
        result.set_data(rotation)
        result.check_structure()
        if any(cyclic_order(rotation[v]) != order for v, order in choices.items()):
            raise ValueError("Recovered embedding changed a chosen rotation")
        return result


def minimum_orders(graph, costs, *, objective="sum"):
    """Minimize the sum of costs or the product of positive rational weights."""
    if objective not in ("sum", "product"):
        raise ValueError("the rotation objective must be 'sum' or 'product'")
    multiplicative = objective == "product"
    if multiplicative and any(w <= 0 for table in costs.values() for w in table.values()):
        raise ValueError("a rotation weight in a product must be positive")
    aggregate = prod if multiplicative else sum
    oracle = RotationOracle(graph)
    baseline = {v: cyclic_order(oracle.embedding.neighbors_cw_order(v)) for v in costs}
    domains = {}
    for v, table in costs.items():
        if len(graph[v]) != 4 or set(table) != set(four_orders(graph[v])):
            raise ValueError("Each scored site needs its three labeled four-edge orders")
        domains[v] = [baseline[v], *(t for t in table if t != baseline[v] and oracle.test({v: t}))]

    # A parallel four-slot skeleton can couple its two poles. Binary variables
    # also coincide when they record the same relative flip between skeletons.
    pending = set(costs)
    classes = []
    while pending:
        v = min(pending)
        pending.remove(v)
        options = [{v: choice} for choice in domains[v]]
        if len(options) > 1:
            for w in sorted(pending):
                if len(domains[w]) != len(options):
                    continue
                maps = [[b for b in domains[w] if oracle.test({v: a, w: b})] for a in domains[v]]
                if all(len(row) == 1 for row in maps) and len({row[0] for row in maps}) == len(options):
                    for option, row in zip(options, maps):
                        option[w] = row[0]
                    pending.remove(w)
        prices = [aggregate(costs[w][t] for w, t in option.items()) for option in options]
        classes.append((v, options, prices))

    picks = [min(range(len(prices)), key=prices.__getitem__) for v, options, prices in classes]
    binary = {i: v for i, (v, options, prices) in enumerate(classes) if len(options) == 2}

    def flip_test(flipped):
        return oracle.test({v: classes[i][1][int(i in flipped)][v] for i, v in binary.items()})

    def flip_penalty(i):
        a, b = classes[i][2]
        if multiplicative:
            return Fraction(max(a, b), min(a, b))
        return abs(a - b)

    # Distinct cycle constraints in the skeleton tree use disjoint binary
    # classes. Once twins coincide, two simultaneous flips detect their cycle.
    constrained = {i for i in binary if not flip_test({i})}
    while constrained:
        i = min(constrained)
        cycle = {i, *(j for j in constrained if j != i and flip_test({i, j}))}
        if len(cycle) < 3:
            raise ValueError("Inconsistent four-valent rotation classes")
        if sum(picks[j] for j in cycle) % 2:
            j = min(cycle, key=flip_penalty)
            picks[j] ^= 1
        constrained -= cycle

    orders = {}
    for choice, (_, options, prices) in zip(picks, classes):
        orders.update(options[choice])
    if not oracle.test(orders):
        raise ValueError("Recovered orders do not have a planar realization")
    return orders, aggregate(costs[v][t] for v, t in orders.items()), oracle.recover(orders)


def two_cells(seed=None):
    from shared_fano_nae_exteriors import wire_packets

    # In one articulation bank packet 11 excludes the shared port. Its bridge
    # to packet 0 in the other source block can share a private site legally.
    joins = []
    out = [[(2*v, 11), (2*v, 8)] for v in range(4)]
    incoming = [[(2*v+1, i) for i in range(3)] for v in range(4)]
    spare = [[(2*v, 9), (2*v, 10), (2*v+1, 3)] for v in range(4)]
    for v in range(4):
        joins.extend((a, b, 1) for a, b in product(out[v], incoming[(v+1) % 4]))
        joins.append((out[v][0], incoming[v][0], 1))
    for u, v in ((0, 2), (1, 3)):
        joins.extend((a, b, 1) for a, b in product(spare[u], spare[v]))
    joins.append((spare[0][0], spare[1][0], 1))
    return wire_packets(8, joins, seed)


def parity_cycle(size, seed=None):
    from high_load_fano_ports import available_packets
    from shared_fano_nae_exteriors import wire_packets

    banks = available_packets(2*size)
    joins = []
    for i in range(size):
        left = [2*((i-1) % size)+j for j in range(2)]
        right = [2*i+j for j in range(2)]
        if i == 0:
            right.reverse()
        endpoints = []
        for a, b in zip(left, right):
            la = [banks[a].pop() for _ in range(3)]
            lb = [banks[b].pop() for _ in range(3)]
            joins.extend((u, v, 1) for u, v in product(la, lb))
            endpoints.append(la[0])
        joins.append((*endpoints, 1))
    return wire_packets(4*size, joins, seed)


def literal_pair_checks():
    from fractions import Fraction as F
    from four_class_fano_cells import PrintedSharing, sharing_components, table_for

    lifts = 0
    for seed in (None, 17, 29):
        model = PrintedSharing(two_cells(seed))
        parts = sharing_components(model)
        assert len(parts) == 2
        core = sorted({r for j in model.joins for r in (j.u, j.v)})
        assert len(core) == 4
        tables = [table_for(joins, core) for joins in parts]
        errors = [cell_costs(table, core) for table in tables]
        assert sorted(sum(v[o] for v in errors) for o in four_orders(core)) == [F(1, 2), F(1, 2), F(3, 2)]
        assert all(min(e.values()) == 0 for e in errors)
        for signs in product((1, -1), repeat=4):
            bits = dict.fromkeys(model.cores, 0)
            bits.update({v: int(s < 0) for v, s in zip(core, signs)})
            word, loss = model.complete(bits)
            assert loss == sum(table[signs] for table in tables)
            lifts += 1
        assert min(sum(t[s] for t in tables) for s in tables[0]) == 0
    return lifts


def face_orders(graph, scored):
    """Enumerate oriented rotations and test Euler's formula independently."""
    vertices = list(graph)
    edges = [(u, v) for u in vertices for v in graph[u]]
    choices = []
    for v in vertices:
        first, *others = sorted(graph[v])
        choices.append([(first, *tail) for tail in permutations(others)])
    feasible = set()
    count = 0
    for orders in product(*choices):
        clockwise = {v: {arm: order[(j+1) % len(order)] for j, arm in enumerate(order)}
                     for v, order in zip(vertices, orders)}
        visited = set()
        faces = 0
        for dart in edges:
            if dart in visited:
                continue
            faces += 1
            while dart not in visited:
                visited.add(dart)
                u, v = dart
                dart = (v, clockwise[v][u])
        if len(vertices) - graph.number_of_edges() + faces == 2:
            by_vertex = dict(zip(vertices, orders))
            feasible.add(tuple(cyclic_order(by_vertex[v]) for v in scored))
        count += 1
    return feasible, count


def plane_checks():
    import networkx as nx
    from fractions import Fraction as F
    from random import Random
    from four_class_fano_cells import solve

    rng = Random(731)
    counts = 0
    models = [nx.complete_bipartite_graph(2, 4), nx.octahedral_graph(), nx.wheel_graph(5)]
    mixed = nx.Graph()
    mixed.add_edges_from(((0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)))
    models.append(mixed)
    rigid = nx.Graph()
    rigid.add_edges_from(e for component in ((0, 1, 2, 3), (0, 1, 4, 5))
                         for e in combinations(component, 2) if e != (0, 1))
    models.append(rigid)
    cut = nx.complete_graph(4)
    cut.add_edge(0, 4)
    cut.add_edges_from(((1, 5), (5, 6), (6, 1)))
    models.append(cut)
    for size in range(3, 8):
        graph = nx.Graph()
        for i, track in product(range(size), range(2)):
            connector = size + 2*i + track
            graph.add_edges_from(((i, connector), (connector, (i+1) % size)))
        models.append(graph)
    face_count = 0
    for graph in models:
        scored = [v for v in graph if graph.degree(v) == 4]
        oracle = RotationOracle(graph)
        full = [dict(zip(scored, sel)) for sel in product(*(four_orders(graph[v]) for v in scored))]
        feasible = [a for a in full if oracle.test(a)]
        if graph.number_of_nodes() <= 12:
            direct, nrot = face_orders(graph, scored)
            assert direct == {tuple(a[v] for v in scored) for a in feasible}
            face_count += nrot
        for _ in range(3):
            costs = {v: {o: rng.randrange(12) for o in four_orders(graph[v])} for v in scored}
            orders, minimum, embedding = minimum_orders(graph, costs)
            assert orders in feasible and minimum == min(sum(costs[v][o] for v, o in a.items()) for a in feasible)
            embedding.check_structure()
        counts += len(full)
    for seed in (None, 17, 29):
        result = solve(two_cells(seed), optimize_orders=True)
        assert F(result["summed_uniform_error"]) == F(1, 2) and result["native_loss"] == 0
    for size in (3, 4, 7):
        result = solve(parity_cycle(size, 29), optimize_orders=True)
        assert F(result["summed_uniform_error"]) == F(3, 2) and result["native_loss"] <= 3
    return counts, face_count


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plane", action="store_true", help="Run the NetworkX embedding and native decoder controls")
    args = parser.parse_args()
    print(f"Checked {literal_pair_checks()} literal lifts on coupled four-terminal cells.")
    if args.plane:
        n, faces = plane_checks()
        print(f"Checked {n:,} candidate order assignments, {faces:,} oriented rotation systems and six native decodes.")
