"""Reproduce the pinned native Ising reduction without a matching on its cubic input."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_cubic_fano_port_marginal import pinned_graph
from cubic_fano_port_marginal import CubicPortLaw
from shared_fano_nae_exteriors import fails


def three_odd_components():
    """The central vertex is joined to three subdivided copies of K4."""
    edges = []
    for start in (1, 6, 11):
        edges.extend((a, b) for a, b in combinations(range(start, start + 4), 2)
                     if (a, b) != (start, start + 1))
        tip = start + 4
        edges.extend(((start, tip), (start + 1, tip), (tip, 0)))
    return edges


def verify(n, edges, pin_ordinary):
    s = F(1, 8)
    t = s*s
    bond = 2*s/(1+t)
    rows, fixed, pins = pinned_graph(n, edges, None, [-1]*len(edges), pin_ordinary)
    law = CubicPortLaw(rows, fixed, pins, t)
    assert len(rows) == 228*n
    assert len(law.ports) == n and len(law.bonds) == len(edges)
    assert all(field == [t, 1] for field in law.fields.values())
    for u, v in edges:
        matrix = law.neighbors[law.ports[u]][law.ports[v]]
        for i, j in product(range(2), repeat=2):
            assert matrix[i][j] == (s*(1+t))*s**(i+j)*bond**int(i == j)
    scale = law.constant*t**n*(s*(1+t))**len(edges)
    zero = dict.fromkeys(law.ports, 0)
    assert scale == law.weight(zero)/bond**len(edges)

    native = Counter()
    if n == 4 and pin_ordinary:
        free = sorted({abs(lit) for row in rows for lit in row} - fixed.keys() - pins.keys())
        assert len(free) == n + len(edges)
        for values in product(range(2), repeat=len(free)):
            word = fixed | pins | dict(zip(free, values))
            key = tuple(word[v] for v in law.ports)
            native[key] += t**sum(fails(row, word) for row in rows)

    rng = Random(18473)
    words = (product(range(2), repeat=n) if n == 4 else
             (tuple(rng.getrandbits(1) for _ in range(n)) for _ in range(256)))
    checked = 0
    for values in words:
        native_mass = law.weight(dict(zip(law.ports, values)))
        equal = sum(values[u] == values[v] for u, v in edges)
        assert native_mass == scale*s**sum(values)*bond**equal
        if native:
            assert native[values] == native_mass
        checked += 1
    return checked


if __name__ == "__main__":
    tetrahedron = list(combinations(range(4), 2))
    bridged = three_odd_components()
    assert Counter(v for edge in bridged for v in edge) == dict.fromkeys(range(16), 3)
    # Each five-site lobe needs its bridge in every perfect matching. They meet at 0.
    for start in (1, 6, 11):
        lobe = set(range(start, start+5))
        assert [e for e in bridged if len(lobe.intersection(e)) == 1] == [(start+4, 0)]
    atoms = sum(verify(n, edges, pins) for n, edges in ((4, tetrahedron), (16, bridged))
                for pins in (False, True))
    print(f"{atoms} port masses, 1,024 complete tetrahedral words, "
          "and three necessary bridges incident to one vertex.")
