"""Finite controls for interval completion and one-sided commutator charges."""

from itertools import combinations, permutations, product


def pair(u, v):
    return (min(u, v), max(u, v))


def order_cost(order, required, forbidden):
    return sum(pair(k, j) in forbidden
               for a, i in enumerate(order)
               for b, j in enumerate(order[a + 1:], a + 1)
               if pair(i, j) in required
               for k in order[a + 1:b])


def minimal_intervals(order, required):
    left = {}
    edges = set()
    for r, j in enumerate(order):
        left[j] = min((p for p, i in enumerate(order[:r]) if pair(i, j) in required), default=r)
        for i in order[left[j]:r]:
            edges.add(pair(i, j))
    return edges


def interval_graphs(n):
    # Enumerate independent interval starts for ordered, distinct right endpoints.
    graphs = set()
    for order in permutations(range(n)):
        for starts in product(*(range(r + 1) for r in range(n))):
            edges = frozenset(pair(order[k], order[r])
                              for r, left in enumerate(starts) for k in range(left, r))
            graphs.add(edges)
    return graphs


def check_graphs(n):
    pairs = tuple(combinations(range(n), 2))
    graphs = interval_graphs(n)
    orders = tuple(permutations(range(n)))
    instances = order_checks = 0
    for states in product(range(3), repeat=len(pairs)):
        required = {e for e, state in zip(pairs, states) if state == 1}
        forbidden = {e for e, state in zip(pairs, states) if state == 2}
        best_fill = min(len(graph & forbidden) for graph in graphs if required <= graph)
        best_cost = None
        degree = max(sum(i in e for e in required) for i in range(n))
        for order in orders:
            cost = order_cost(order, required, forbidden)
            fill = len(minimal_intervals(order, required) & forbidden)
            assert fill <= cost <= degree * fill
            best_cost = cost if best_cost is None else min(best_cost, cost)
            order_checks += 1
        assert best_fill <= best_cost <= degree * best_fill
        assert (best_fill == 0) == (best_cost == 0)
        # Pauli strings as pairs of bit masks. Only forbidden pairs have symplectic product 1.
        x = [0] * n
        z = [0] * n
        for bit, (u, v) in enumerate(sorted(forbidden)):
            x[u] |= 1 << bit
            z[v] |= 1 << bit
        for i, j in pairs:
            assert ((x[i] & z[j]) ^ (z[i] & x[j])).bit_count() % 2 == ((i, j) in forbidden)
        instances += 1
    return instances, order_checks


if __name__ == "__main__":
    instances, orders = check_graphs(4)
    print(f"{instances} graph sandwiches and Pauli realizations, {orders} order costs passed")
