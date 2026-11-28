"""Independent native-matrix and coordinate controls for the uniform feasible join proposal."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

from check_affine_physical_xor_path import scattered
from check_neutral_grid_faces import boundary, grouped_native_masses, plus
from check_planar_physical_parity_joins import scalar_and_gate_controls
from check_physical_gate_graph import body_fixture, holds
from check_physical_parity_block_connectors import decoded
from check_xor_output_parity_path import small
from interior_selector_marginal import IDENTITY, bridge, mul, private
from physical_xor_parent_law import ParentStage
from planar_physical_parity_joins import locality_error
from sampling_neutral_grid_faces import FacePath, from_grid_face_clauses, square_grid
from uniform_joins_on_the_neutral_grid import buffered_grid_order, distinguished_edges, prepare_uniform_join
from xor_output_parity_path import ParityPath, ParityStage


def orientation(origin, generators, labels):
    word = origin
    for j, generator in enumerate(generators):
        if labels >> j & 1:
            word ^= generator
    return word


def switched_coordinates(labels, word, distinguished):
    for face, edge in distinguished.items():
        labels = (labels & ~(1 << face)) | ((word >> edge & 1) << face)
    return labels


def logical_controls(rng):
    demands = fibers = toggles = large = 0
    for rows, cols in ((2, 2), (2, 3), (3, 3)):
        edges, _, faces, _ = square_grid(rows, cols, ())
        distinguished = distinguished_edges(rows, cols)
        for charge in range(1 << (rows*cols)):
            if charge.bit_count() % 2:
                continue
            odd = [divmod(i, cols) for i in range(rows*cols) if charge >> i & 1]
            _, anchor, _, _ = square_grid(rows, cols, odd)
            new = {}
            for labels in range(1 << len(faces)):
                w = orientation(anchor, faces, labels)
                new[switched_coordinates(labels, w, distinguished)] = w
                assert boundary(edges, w) == charge
            assert len(new) == 1 << len(faces)
            for labels, w in new.items():
                for face, edge in distinguished.items():
                    assert (w >> edge & 1) == (labels >> face & 1)
                    assert w ^ new[labels ^ (1 << face)] == faces[face]
                    toggles += 1
            demands += 1
            fibers += len(new)
    for rows, cols, periodic in ((9, 14, False), (32, 32, False), (4, 6, True), (16, 16, True)):
        edges, anchor, faces, _ = square_grid(rows, cols, (), periodic=periodic)
        chosen = distinguished_edges(rows, cols, periodic=periodic)
        assert len(chosen) == ((rows*cols)//2 if periodic else ((rows-1)*(cols-1)+1)//2)
        marks = sum(1 << edge for edge in chosen.values())
        labels = rng.getrandbits(len(faces))
        base = orientation(anchor, faces, labels)
        new = switched_coordinates(labels, base, chosen)
        for face, edge in chosen.items():
            assert faces[face] & marks == 1 << edge
            other = switched_coordinates(labels ^ (1 << face), base ^ faces[face], chosen)
            assert other == new ^ (1 << face) and boundary(edges, faces[face]) == 0
            large += 1
    return demands, fibers, toggles, large


def physical_layout():
    rows, cols = 3, 3
    edges, _, _, _ = square_grid(rows, cols, ())
    k = 2*len(edges)
    clauses, _, p = body_fixture(k+1, [(i, i+1) for i in range(k) for _ in range(24)], None, 2, 2, 58359)
    # Send each rail to the other half of the physical path.
    pairs = [(p[i:i+2], p[i+len(edges):i+len(edges)+2]) for i in range(len(edges))]
    order, demand = buffered_grid_order(clauses, 2, rows, cols, (), pairs)
    assert len(set(order)) == len(order) == len(clauses)
    changed = [clauses[j] for j in order]
    assert Counter(clauses) == Counter(changed) and len(changed[demand]) == 1
    path = from_grid_face_clauses(changed, 2, demand, rows, cols, (), pairs)
    st = path.local.stage
    chosen = distinguished_edges(rows, cols)
    marked = {g for i in chosen.values() for g in st.edge_groups[path.pairs[i][0]]}
    paired = Counter()
    keys = st.base.letters
    for i in range(1, len(keys)):
        g, slot = keys[i]
        if keys[i-1] == (g, slot) and g in marked:
            assert all(st.base.groups[keys[j][0]].kind == "equality" for j in (i-2, i+1, i+2))
            paired[g, slot] += 1
    assert len(paired) == 24*21*len(chosen) and set(paired.values()) == {1}
    assert not st.pins
    return len(clauses), len(st.base.groups), len(marked), len(paired)


def old_two_face_control(rng):
    odd = [(r, c) for r in range(2) for c in range(3)]
    edges, origin, faces, _ = square_grid(2, 3, odd)
    k = 2*len(edges)
    body, rows, _ = scattered(41021, k, signed_edge=None, grouped=True)
    st = body.stage
    body = replace(body, stage=ParentStage(st.base, st.reads, st.count, {i: i % 2 for i in range(st.count)}))
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    path = FacePath(raw, [(2*i, 2*i+1) for i in range(len(edges))], origin, faces)
    masses = grouped_native_masses(body, rows, [path.raw_word(j) for j in range(4)])
    total = sum(masses.values())
    excess = F(4*sum(w*w for w in masses.values()), total*total)-1
    assert F(7, 10**34) < excess < F(8, 10**34)
    draw = prepare_uniform_join(path)
    for _ in range(3):
        bits, colors = draw(rng)
        raw_word, _, _ = decoded(body, raw.stage, bits, colors)
        assert raw_word in masses and len(bits) == 157 and len(colors) == 2420
    return len(masses), float(excess), 3


class NativeRailTransfer:
    """A short repeated-gate path with two free selectors and all path parents free.

    Each control uses both repeats and two opposed selector implications as buffers.
    Site-dependent matrix products sum named copy words, parities, parents and colors.
    """

    def __init__(self, selectors, spacer=1):
        self.selectors = selectors
        body, literal = small(2, {})
        indexed = dict(zip(body.stage.base.letters, literal))
        self.native = [indexed[0, j] for j in range(21)]
        self.work_ids = body.work_ids[0]
        matrix = {(truth, probe): mul(private(truth, probe),
                  [[x//3 for x in row] for row in bridge(spacer, int(probe))])
                  for truth, probe in product((0, 1), repeat=2)}
        self.probe = matrix[selectors[0], 1]
        s, t = selectors
        left, right = matrix[int(not s or t), 0], matrix[int(s or not t), 0]
        self.control = {}
        for truth in (0, 1):
            ordinary = matrix[truth, 0]
            self.control[False, truth] = mul(mul(ordinary, left), mul(ordinary, right))
            self.control[True, truth] = mul(mul(ordinary, ordinary), mul(left, right))
        self.copy = lru_cache(maxsize=None)(self._copy)
        self.edge = lru_cache(maxsize=None)(self._edge)

    def _copy(self, selector, left, right, marked):
        fields = [[[0]*3 for _ in range(3)] for _ in range(2)]
        for work in product((0, 1), repeat=5):
            bits = {1: left, 2: right, 3: selector} | dict(zip(self.work_ids, work))
            mat = IDENTITY
            for row in self.native:
                mat = mul(mat, self.control[marked, holds(row, bits)])
            fields[work[0]] = plus(fields[work[0]], mat)
        return fields

    def _edge(self, left, right, marked, z):
        a, b = [self.copy(s, left, right, marked) for s in self.selectors]
        # Include the native left-parent letter exactly once at each path edge.
        parent = self.control[False, int(self.selectors[0] or not left)]
        return mul(parent, plus(mul(a[0], b[z]), mul(a[1], b[z ^ 1])))

    def finish(self, last):
        p = self.control[False, int(self.selectors[0] or not last)]
        for selector in self.selectors:
            reward = plus(self.control[False, 1], self.control[False, selector])
            p = mul(p, reward)
        return mul(p, self.probe)

    def mass(self, word, width, marks):
        partial = [IDENTITY, IDENTITY]
        for e in range(width):
            partial = [plus(*(mul(partial[left], self.edge(left, right, e in marks, word >> e & 1))
                              for left in (0, 1))) for right in (0, 1)]
        final = plus(*(mul(partial[i], self.finish(i)) for i in (0, 1)))
        return sum(final[i][i] for i in range(3))

    def explicit_parents(self, word, width, marks):
        total = 0
        for parents in product((0, 1), repeat=width+1):
            m = IDENTITY
            for e, (left, right) in enumerate(zip(parents, parents[1:])):
                m = mul(m, self.edge(left, right, e in marks, word >> e & 1))
            m = mul(m, self.finish(parents[-1]))
            total += sum(m[i][i] for i in range(3))
        return total

def free_native_grid():
    edges, anchor, faces, _ = square_grid(2, 3, [(r, c) for r in range(2) for c in range(3)])
    pivots = distinguished_edges(2, 3)
    marks = {2*e for e in pivots.values()}
    width = 2*len(edges)
    words = {}
    for labels in range(1 << len(faces)):
        u = orientation(anchor, faces, labels)
        y = switched_coordinates(labels, u, pivots)
        words[y] = sum(1 << (2*e+1-(u >> e & 1)) for e in range(len(edges)))
    totals = Counter()
    parent_checks = 0
    for selectors in product((0, 1), repeat=2):
        transfer = NativeRailTransfer(selectors)
        for short in range(4):
            assert transfer.mass(short, 2, {0}) == transfer.explicit_parents(short, 2, {0})
            parent_checks += 1
        for labels, word in words.items():
            totals[labels] += transfer.mass(word, width, marks)
    assert len(set(totals.values())) == 4
    total = sum(totals.values())
    # Subtract integers before dividing so even a very small excess is resolved.
    excess_num = len(words)*sum(w*w for w in totals.values())-total*total
    assert excess_num == sum((totals[i]-totals[j])**2 for i in totals for j in totals if i < j)
    assert 8*total*total < excess_num*10**28 < 9*total*total
    face = next(iter(pivots))
    gaps = []
    for i in words:
        if i >> face & 1:
            continue
        high, low = totals[i | (1 << face)], totals[i]
        assert 29*(high+low) < 10**15*(high-low) < 30*(high+low)
        gaps.append((high-low)/(high+low))
    return parent_checks, len(totals), excess_num/(total*total), gaps


def original_strengths():
    d = F(2, 21325)
    checks = 0
    for a in (200000, 2**24, 10**100):
        j = 5*(20+a.bit_length())
        theta, zeta, error = locality_error(a, j, j)
        assert zeta < F(1, 16) and error < d*theta/8
        kappa = F(3, 1024**j-1)
        assert (a*(7+8*j)+1)*kappa < F(1, 101)
        assert 2*(a*(5+16*j)+1)*kappa < F(1, 2)
        assert (1+kappa)**2-1 < F(1, 64*1024)
        # Initial large-N cutoff is uniform in all label environments and demands.
        minimum_n = (32*d.denominator*theta.denominator).bit_length()
        assert F(4, 1 << minimum_n) < d*theta/8
        checks += 1
    return checks


def conditional_moments():
    p = F(3, 5)
    cases = 0
    for depth in (1, 2, 3):
        for biases in product((p, F(4, 5)), repeat=(1 << depth)-1):
            masses = [F(1)]
            for i in range(depth):
                advanced = []
                for j, mass in enumerate(masses):
                    bias = biases[(1 << i)-1+j]
                    advanced.extend((mass*(1-bias), mass*bias))
                masses = advanced
            moment = (1 << depth)*sum(x*x for x in masses)
            lower = (1+(2*p-1)**2)**depth
            assert moment >= lower and (moment == lower) == all(value == p for value in biases)
            cases += 1
    return cases


if __name__ == "__main__":
    rng = Random(39008)
    print("Demands, coordinate words, exact face flips and growing-grid pivots:", logical_controls(rng), flush=True)
    print("Original strength bounds:", original_strengths(), flush=True)
    print("Literal gate coefficient, native gate words and parity-loss comparisons:",
          scalar_and_gate_controls(), flush=True)
    print("History-dependent collision moment bounds:", conditional_moments(), flush=True)
    print("Printed rows, groups, marked copies and switched repetitions:", physical_layout(), flush=True)
    print("Archived two-face masses, excess moment and uniform-completion draws:", old_two_face_control(rng), flush=True)
    print("Free-parent checks, native masses, excess moment and conditional signed gaps:", free_native_grid(), flush=True)
