"""Compare the graphic optimum-face and boundary projections with original supports."""
from itertools import combinations


def check_graph(n, edges):
    m = len(edges)
    incident = [sum(1 << j for j, e in enumerate(edges) if v in e) for v in range(n)]
    checked_pairs = 0
    optima = 0
    for spin in range(1 << n):
        cut = sum((((spin >> u) ^ (spin >> v)) & 1) << j for j, (u, v) in enumerate(edges))
        positive = sum(1 << j for j, (u, v) in enumerate(edges) if spin >> u & spin >> v & 1)
        feasible = all(not ((positive & inc).bit_count() % 2) for inc in incident)
        optimal_for_spin = 0
        boundary_accepts = False
        for cycle in range(1 << m):
            spokes = sum(((cycle & inc).bit_count() % 2) << v for v, inc in enumerate(incident))
            assert spokes.bit_count() % 2 == 0
            if spokes & spin or cycle & cut:
                continue
            checked_pairs += 1
            z = ((1 << m)-1) ^ cut ^ cycle
            optimal_for_spin += not z
            boundary_accepts |= all(not ((z & inc).bit_count() % 2) for inc in incident)
        assert optimal_for_spin == int(feasible)
        assert boundary_accepts == feasible
        optima += optimal_for_spin
    return checked_pairs, optima


def main():
    instances = pairs = optimal = 0
    for n in range(5):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            graph = [edge for i, edge in enumerate(all_edges) if mask >> i & 1]
            p, o = check_graph(n, graph)
            instances += 1
            pairs += p
            optimal += o
    print(f'{instances} graphs, {pairs} legal pairs, {optimal} optimum fibers')


if __name__ == '__main__':
    main()
