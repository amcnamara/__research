"""Exact two-port fibers, quotient reconstruction, and signed subdivision controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sampling_closed_quaternary_additions import make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from eliminating_closed_quaternary_components import QuotientElimination
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, DIGITS
from subdividing_closed_quaternary_registers import SubdividedRegisters


def check_cell(cell):
    """Enumerate five four-valued internal edges in the received literal tables."""
    m0, m1, m2, m3 = (p.outputs for p in cell.packets)
    counts = Counter()
    for a, c, b, e, h in product(DIGITS, repeat=5):
        if m2[4*a+b] == h and m3[4*c+e] == h:
            for x, y in product(DIGITS, repeat=2):
                if m0[4*x+a] == c and m1[4*y+b] == e:
                    counts[x,y] += 1
    assert counts == {(x, x): 16 for x in DIGITS}


def recover_quotient(old, subdivision, rng):
    rows = list(subdivision.rows)
    rng.shuffle(rows)
    new = ClosedQuaternaryLaw(rows, names=subdivision.names)
    length = subdivision.length
    edges = len(old.graph.edges)
    assert new.n == old.n+4*edges*length
    assert len(new.roots) == old.n+edges*length
    assert len(new.crossed) == (1+length)*edges
    assert new.padding == old.padding
    neighbors = [set() for _ in new.roots]
    for e in new.crossed:
        (v, _), (w, _) = new.graph.uses[e]
        u, t = new.owner[v], new.owner[w]
        assert u != t and t not in neighbors[u]
        neighbors[u].add(t)
        neighbors[t].add(u)
    # A retained original private helper identifies each old packet after shuffle.
    helpers = {a: v for v, packet in enumerate(old.tables) for a in packet.helpers}
    original = {}
    for v, packet in enumerate(new.tables):
        tags = {helpers[a] for a in packet.helpers if a in helpers}
        if tags:
            assert len(tags) == 1
            original[new.owner[v]] = tags.pop()
    assert set(original.values()) == set(range(old.n)) and len(original) == old.n
    components = Counter(new.owner.values())
    assert all(len(neighbors[u]) == (3 if u in original else 2) and
               components[u] == (1 if u in original else 4) for u in range(len(neighbors)))
    recovered = set()
    for u in original:
        for first in neighbors[u]:
            prev, v = u, first
            for _ in range(length):
                assert v not in original
                (nxt,) = neighbors[v]-{prev}
                prev, v = v, nxt
            recovered.add((original[u], original[v]))
    assert recovered == {(u, v) for u, adj in enumerate(old.graph.adj) for v in adj}
    assert all(neighbors[u].isdisjoint(original) for u in original)  # empty 3-core
    return new


def small_controls():
    rng = Random(5913)
    edges = list(combinations(range(4), 2))
    tests = [(set(), False, 1), (set(), False, 2), ({2, 3}, True, 1),
             (set(range(6)), True, 2), ({0}, True, 3)]
    frames = set()
    trials = checked = full = 0
    counts = []
    for i, (cross, general, length) in enumerate(tests):
        rows = make_rows(edges, cross, rng, general=general)
        if i == 1:
            base = ClosedQuaternaryLaw(rows)
            site = base.registers[base.tables[0].ports[0]][0]
            # Only one incident use changes its low bit: summing parities now gives 0=1.
            rows = tuple(tuple(-x if v == 0 and abs(x) == site else x for x in row)
                         for v, packet in enumerate(base.tables) for row in packet.rows)
        old = ClosedQuaternaryLaw(rows, names=max(abs(x) for row in rows for x in row)+2)
        source = SubdividedRegisters(old, length)
        new = recover_quotient(old, source, rng)
        masks = literal_masks(new.rows)
        for cell in source.cells:
            if cell.frame not in frames:
                check_cell(cell)
                frames.add(cell.frame)
        words = []
        for digits in product(DIGITS, repeat=len(old.chords)):
            trials += 1
            values = old.tree_trial(digits)
            if values is not None:
                words.append(old.named_word(values))
        engine = QuotientElimination(new)
        count = engine.count()
        assert count == len(words)*source.fiber_size
        assert Fraction(count, 4**len(new.chords)) == Fraction(len(words), 4**len(old.chords))
        if i < 2:
            assert bool(words) == (i == 0)
        old_masks = literal_masks(rows)
        for word in words:
            for padding in DIGITS:
                original = word | (padding << (old.names-2))
                lifted = {source.extend(original, k)
                          for k in (0, source.fiber_size-1, rng.randrange(1, source.fiber_size-1))}
                assert len(lifted) == 3
                for atom in lifted:
                    assert not loss(masks, atom) and source.project(atom) == original
                    checked += 1
        if count:
            # Separate register-level solver chooses the expanded word from all solutions.
            for index in (0, count//2, count-1):
                atom = new.named_word(engine.unrank(index), rng.randrange(4))
                assert not loss(masks, atom) and not loss(old_masks, source.project(atom))
                full += 1
        counts.append((length, len(words), count))
    return len(frames), trials, checked, full, counts


def split_torus(side):
    # Split a square torus site into its horizontal and vertical cubic packets.
    # Contracting the third edge recovers the original square torus as a minor.
    edges = []
    for r, c in product(range(side), repeat=2):
        cell = r*side+c
        edges.extend(((2*cell, 2*(r*side+(c+1) % side)),
                      (2*cell+1, 2*((r+1) % side*side+c)+1), (2*cell, 2*cell+1)))
    return edges


def growing_controls():
    rng = Random(139)
    controls = []
    for side, length in ((3, 1), (4, 2), (6, 2)):
        edges = split_torus(side)
        rows = make_rows(edges, {j for j in range(len(edges)) if j % 3}, rng)
        old = ClosedQuaternaryLaw(rows)
        new = SubdividedRegisters(old, length)
        received = recover_quotient(old, new, rng)
        known = 0  # All frames on these source tests preserve zero, including swaps.
        assert not loss(literal_masks(rows), known)
        word = new.extend(known, rng.randrange(new.fiber_size))
        assert not loss(literal_masks(received.rows), word) and new.project(word) == known
        controls.append((side, old.n, received.n, len(received.rows), len(received.roots),
                         len(received.crossed), new.fiber_size.bit_length()-1))
    return controls


if __name__ == "__main__":
    print("cell frames, old tree trials, forward full words, reverse full words, exact counts",
          small_controls(), flush=True)
    print("torus side, old/new packets, literal rows, quotient vertices/edges, log2 fiber",
          growing_controls(), flush=True)
