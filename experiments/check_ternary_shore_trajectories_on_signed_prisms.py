"""Compare every target and unranked word with literal three-state products on short prisms."""

from collections import defaultdict
from itertools import product
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreTrellis


def literal_counts():
    rng = Random(128017)
    tests = words = 0
    for size in (2, 3, 5, 6):
        graph = nx.path_graph(size+1)
        law = SimpleNamespace(n=len(graph), ends=list(graph.edges()))
        for phase in range(2):
            old = sum(1 << j for j in graph if j % 2 == phase)
            options = []
            for u, v in law.ends:
                energies = local_prices(0, old >> u & 1, old >> v & 1)
                floor = min(energies)
                options.append([x for x, energy in enumerate(energies) if energy == floor])
            for rank in (0, 1, 2, 4, 7):
                columns = [rng.getrandbits(rank) for _ in range(law.n + 12 * size)]
                fiber = SimpleNamespace(columns=columns)
                counts = defaultdict(set)
                for choices in product(*options):
                    word = old | sum(x << (law.n + 12*i) for i, x in enumerate(choices))
                    counts[assignment_syndrome(columns, word)].add(word)
                for target in range(1 << rank):
                    fiber.target = target
                    table = ShoreTrellis(law, old, fiber, rank)
                    assert table.width <= table.excess + 2
                    assert table.count == len(counts[target])
                    assert {table.unrank(i) for i in range(table.count)} == counts[target]
                    tests += 1
                    words += table.count
    return tests, words


def missing_digit():
    # The two active leaves never both equal one, despite spanning two dimensions.
    law = SimpleNamespace(n=2, ends=[(0,1)])
    columns = [0]*14
    columns[7:9] = [1, 2]
    impossible = ShoreTrellis(law, 1, SimpleNamespace(columns=columns, target=3), 0)
    assert impossible.width == impossible.count == 0 and len(impossible.prefix) == 2


def concurrent_matches():
    """The one extra parity is covered by the contemporaneous signed port reader."""
    from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore
    from check_shore_syndrome_intersections_on_numbered_sat_prisms import count_oracle, signed_blocks
    from signed_prism_ports_as_general_perfect_matchings import GeneralShore, exact_count
    for k in (2,4):
        p, rows, _ = signed_blocks(k)
        old = sum(1 << x for x,bit in nx.bipartite.color(p).items() if bit)
        law = SimpleNamespace(n=len(p), ends=list(p.edges))
        for tau in range(2):
            logical = [(max(row), sum(1 << v for v in row), b ^ (tau if i == len(rows)-1 else 0))
                       for i,(row,b) in enumerate(rows)]
            try:
                MonomerShore(law,old,logical)
            except ValueError as error:
                assert "arity at least three" in str(error)
            else:
                raise AssertionError("unexpected signed-component recognition")
            match = GeneralShore(law,old,logical)
            assert len(match.constraints) == 1
            if k == 2:
                assert match.mass(exact_count) == sum(count_oracle(k,tau))
            print("Signed two-use comparator, size, sign, graph order",k,tau,len(match.graph))


def grouped_columns(k):
    """Input in round-robin order. The measurement system itself reveals each repeated group."""
    copies = 2*k + 1
    numeric = nx.circular_ladder_graph(k*k)
    color = nx.bipartite.color(numeric)
    law = SimpleNamespace(n=len(numeric), ends=list(numeric.edges()))
    old = sum(1 << v for v in numeric if color[v])
    marked = [0]*(law.n + len(law.ends)*12)
    def port(j):
        u, _ = law.ends[j]
        return law.n + 12*j + (0 if color[u] else 5)

    for block in range(k):
        for t in range(copies-1):
            row = 1 << (block*(copies-1) + t)
            marked[port(k*t+block)+4] = row
            marked[port(k*(t+1)+block)+3] = row
    bit = 1 << (k*(copies-1))
    for block in range(k):
        marked[port(block)+3] = bit
    marked[port(k*copies)+3] = bit
    length = len(law.ends)
    weights = []
    for target in (0, bit):
        fiber = SimpleNamespace(columns=marked, target=target)
        recovered = ShoreTrellis(law, old, fiber, 2)
        natural = ShoreTrellis(law, old, fiber, k+1, tuple(range(length))) if k<=8 else None
        assert recovered.width <= 2 and recovered.excess == 1
        if natural is not None:
            assert natural.width >= k and natural.count == recovered.count
        for i in (0, recovered.count//2, recovered.count-1):
            assert assignment_syndrome(marked, recovered.unrank(i)) == target
        weights.append(recovered.count // 3**(length-k*copies-1))
    even = ((2**copies+1)**k + (2**copies-1)**k)//2
    odd = (2**copies+1)**k - even
    assert weights == [2*even+odd, even+2*odd]
    return length, k*(copies-1)+1, recovered.width, max(map(len, recovered.prefix)), even.bit_length()


if __name__ == "__main__":
    print("Targets and complete words checked", *literal_counts())
    missing_digit()
    concurrent_matches()
    for k in (2, 4, 8, 16, 32):
        print("Edges, restricted rank, grouped width, peak keys, even mass bits", *grouped_columns(k))
