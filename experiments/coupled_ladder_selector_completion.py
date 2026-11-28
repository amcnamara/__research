"""Exact controls for the selector-pair obstruction on a coupled equality ladder."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from sampler_local_views import mgg_edges


def check_selector_matchings():
    examples = []
    for k in (3, 8, 32, 100, 512):
        side = 1 + isqrt(8*k - 1)
        edges = mgg_edges(side)
        size = side**2
        neighbors = [set() for _ in range(size)]
        for i, j in edges:
            neighbors[i].add(j)
            neighbors[j].add(i)
        degrees = Counter(v for edge in edges for v in edge)
        assert min(degrees.values()) >= 4 and max(degrees.values()) <= 8
        blocked = set()
        partners = {}
        for i, j in edges:
            if i in blocked or j in blocked:
                continue
            partners[i], partners[j] = j, i
            blocked.update(neighbors[i] | neighbors[j] | {i, j})
        pairs = len(partners) // 2
        assert all(neighbors[i].intersection(partners) == {j} for i, j in partners.items())
        assert size <= 72 * pairs
        examples.append((k, size, pairs))
    return examples


def ring_controls(selectors, auxiliaries, front, tail, exterior):
    t0, t1, t2, t3 = selectors
    gate, reward0, reward1, reward2 = auxiliaries
    # Two disjoint selector edges have interleaved private factors. The final
    # gate clause belongs to the first pair although it does not read t0.
    local = [not t0 or t1, not t1 or t0, t0 or not reward0, t1 or not reward1]
    local.extend((t0, 1-front, gate) != (a, b, 1-(a & b)) for a, b in product(range(2), repeat=2))
    local.extend([not gate or tail, not t1 or exterior, not exterior or t1])
    future = [not t2 or t3, not t3 or t2, t2 or not reward2, not t3 or exterior,
              not exterior or t3, t2 or not tail]
    controls = []
    for i, value in enumerate(local):
        controls.append((True, int(value), False))
        if i in (0, 2, 5):
            controls.append((False, int(future.pop(0)), False))
    controls.extend((False, int(value), False) for value in future)
    controls.append((False, t3, True))
    return controls


def physical_tables(spacer, front, tail, exterior):
    tables = {deleted: Counter() for deleted in (False, True)}
    unit = [[W**spacer]*3 for _ in range(3)]
    factors = {}
    for value, probe, remove in product(range(2), repeat=3):
        connector = unit if remove else bridge(spacer, demand=probe)
        factors[value, bool(probe), bool(remove)] = mul(private(value, probe), connector)
    for selectors in product(range(2), repeat=4):
        for auxiliaries in product(range(2), repeat=4):
            controls = ring_controls(selectors, auxiliaries, front, tail, exterior)
            local = [row[0] for row in controls]
            bridges_to_delete = [here or following for here, following in zip(local, local[1:]+local[:1])]
            for deleted, table in tables.items():
                chain = [factors[value, probe, deleted and affected]
                         for (_, value, probe), affected in zip(controls, bridges_to_delete)]
                table[selectors] += trace_chain(chain)
    return tables, sum(bridges_to_delete), len(controls)


def check_ring():
    odds = Fraction(15*A+3, 15*A+5)
    count = 0
    for spacer in (2, 3):
        rho = Fraction(W**spacer+2, W**spacer-1)
        for front, tail, exterior in product(range(2), repeat=3):
            tables, removed, sites = physical_tables(spacer, front, tail, exterior)
            for prefix_length in range(3):
                for prefix in product(range(2), repeat=prefix_length):
                    ratios = []
                    for deleted in (False, True):
                        cells = Counter()
                        for selectors, mass in tables[deleted].items():
                            if selectors[2:2+prefix_length] == prefix:
                                cells[selectors[:2]] += mass
                        ratios.append(Fraction(cells[0, 0]*cells[1, 1], cells[0, 1]*cells[1, 0]))
                        if not deleted:
                            assert Fraction(min(cells.values()), sum(cells.values())) >= Fraction(A, A+1)**sites / 4
                    actual, isolated = ratios
                    assert isolated == odds**-2
                    assert isolated / rho**(2*removed) <= actual <= isolated * rho**(2*removed)
                    assert actual > 1
                    count += 1
    return count


if __name__ == "__main__":
    for length, size, pairs in check_selector_matchings():
        print(f"{length} rungs: {pairs} induced pairs in {size} selector sites.")
    print(f"Checked {check_ring()} interleaved physical pair tables after summing or pinning future selectors.")
    assert 2**(2*96) >= 2 * 2**8
    assert (Fraction(4, 3))**2 < 2
