"""Reproduce the weighted planar join and the charged-square physical odds test."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_physical_gate_graph import body_fixture, holds
from check_xor_output_parity_path import small
from interior_selector_marginal import A, IDENTITY, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, ROWS, DispersedRing, Group
from physical_xor_parent_law import DecodedGateBody, ParentStage
from planar_physical_parity_joins import (
    PhysicalJoinProposal, PlaneJoins, buffered_repetitions, endpoints, from_planar_clauses, locality_error,
)
from xor_output_parity_path import ParityPath, ParityStage, parity_suffix


def numbered(neighbors):
    index = {}
    rows = []
    for v, around in enumerate(neighbors):
        row = []
        for w in around:
            pair = tuple(sorted((v, w)))
            row.append(index.setdefault(pair, len(index)))
        rows.append(row)
    return rows


TETRA = ((1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1))
THETA = ((0, 1, 2), (2, 1, 0))


def boundary(edges, bits):
    odd = set()
    for bit, (v, w) in zip(bits, edges):
        if bit:
            odd.symmetric_difference_update((v,))
            odd.symmetric_difference_update((w,))
    return frozenset(odd)


def join_controls(rng):
    cases = samples = faces = 0
    graphs = [THETA, numbered(TETRA), ((0, 0, 1), (1, 2, 2))]
    for rotations in graphs:
        edges = endpoints(rotations)
        atoms = list(product(BITS, repeat=len(edges)))
        for odd in {boundary(edges, word) for word in atoms}:
            oracle = PlaneJoins(rotations, odd)
            faces += len(oracle.faces)-1
            assert all(sum(oracle.tails[e] == v for v, e in side) % 2 for side in oracle.faces[1:])
            for fields in ([(1, 1)]*len(edges),
                           [(F(rng.randint(1, 9), 7), F(rng.randint(1, 11), 5)) for _ in edges],
                           [(F(1), F(1, 2**178))]*len(edges)):
                words = {word: prod(pair[z] for pair, z in zip(fields, word))
                         for word in atoms if boundary(edges, word) == odd}
                for pins in ({}, {0: 0}, {0: 1}, {0: 1, 1: 0}, dict(enumerate(rng.choice(atoms)))):
                    expected = sum(price for word, price in words.items()
                                   if all(word[e] == b for e, b in pins.items()))
                    assert oracle.mass(fields, pins) == expected
                    cases += 1
                assert oracle.draw(fields, rng) in words
                samples += 1
    return cases, samples, faces


def charged_grid(side):
    """Each grid link carries a bridge to a four-charge square; return its plane rotation system."""
    neighbors = []

    def vertex():
        neighbors.append([])
        return len(neighbors)-1

    def cycle():
        vs = [vertex() for _ in range(4)]
        for i, v in enumerate(vs):
            neighbors[v] = [vs[(i+1) % 4], vs[(i-1) % 4]]
        return vs

    def link(v, w):
        neighbors[v].append(w)
        neighbors[w].append(v)

    def balloon(root):
        vs = [vertex() for _ in range(4)]
        extra = vertex()
        for i, v in enumerate(vs):
            neighbors[v] = [extra if {i, j} == {0, 1} else vs[j] for j in TETRA[i]]
        neighbors[extra] = [vs[0], vs[1]]
        link(root, extra)

    blocks = [[cycle() for _ in range(side)] for _ in range(side)]
    squares = []
    for j in range(side):
        for i in range(side):
            ports = blocks[j][i]
            for d, (di, dj) in enumerate(((0, -1), (1, 0), (0, 1), (-1, 0))):
                x, y = i+di, j+dj
                if x not in range(side) or y not in range(side):
                    balloon(ports[d])
                elif d in (1, 2):
                    mid = vertex()
                    link(ports[d], mid)
                    link(mid, blocks[y][x][(d+2) % 4])
                    square = cycle()
                    link(mid, square[0])
                    for v in square[1:]:
                        balloon(v)
                    squares.append(square)
    rotations = numbered(neighbors)
    index = {frozenset(edge): i for i, edge in enumerate(endpoints(rotations))}
    edges = [[index[frozenset((v, square[(j+1) % 4]))] for j, v in enumerate(square)]
             for square in squares]
    return rotations, frozenset(v for square in squares for v in square), edges


def grid_controls(rng):
    tested = 0
    for side in (2, 3, 5, 9):
        rotations, odd, squares = charged_grid(side)
        instance = PlaneJoins(rotations, odd)
        assert len(squares) == 2*side*(side-1) and len(odd) == 4*len(squares)
        assert len(instance.faces)-len(instance.edges)+instance.port_count == 2
        for _ in range(20):
            bits = [0]*len(instance.graph_edges)
            for square in squares:
                orientation = rng.randrange(2)
                for e in square[orientation::2]:
                    bits[e] = 1
            assert boundary(instance.graph_edges, bits) == odd and sum(bits) == 2*len(squares)
            tested += 1
    return tested, len(squares), len(instance.graph_edges)


def scalar_and_gate_controls():
    left = [list(map(sum, private(bit))) for bit in BITS]
    left = [[F(x, sum(row)) for x in row] for row in left]
    opened = [[F(1, 3) if c == 0 else sum(x*y for x, y in zip(left[c], left[d]))
               for d in BITS] for c in BITS]
    difference = F(4, 25*(5*A+1))
    for c in BITS:
        assert opened[c][c]+opened[1][1]-opened[c][1]-opened[1][c] == (1-c)*difference
    template, literal = small(2, {})
    by_key = dict(zip(template.stage.base.letters, literal))
    rows = [by_key[0, j] for j in range(21)]
    gate_words = moments = 0
    for phase, parent in product(BITS, ROWS):
        counts = [Counter(), Counter()]
        for word in product(BITS, repeat=5):
            bits = {1: parent[0], 2: parent[1], 3: phase} | dict(zip(template.work_ids[0], word))
            losses = sum(not holds(row, bits) for row in rows)
            counts[word[0]][losses] += 1
            gate_words += 1
        for lam in (F(1, 7), F(1, 2**96)):
            weights = [sum(n*lam**j for j, n in hist.items()) for hist in counts]
            costs = [sum(j*n*lam**j for j, n in hist.items()) for hist in counts]
            p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
            derivative = 2*(1-lam)/(1+lam)**3 if phase else 1/(1+lam)**2
            for copies in (2, 4, 24):
                mass, loss = [1, 0], [0, 0]
                for _ in range(copies):
                    loss, mass = (
                        [sum(loss[s^y]*weights[y]+mass[s^y]*costs[y] for y in BITS) for s in BITS],
                        [sum(mass[s^y]*weights[y] for y in BITS) for s in BITS],
                    )
                bias = 1-2*p
                expected = 4*copies*lam*derivative*bias**(copies-1)/(1-bias**(2*copies))
                assert (mass[1]/mass[0] == (1-bias**copies)/(1+bias**copies)
                        and loss[1]/mass[1]-loss[0]/mass[0] == expected)
                if lam <= F(1, 2**96):
                    assert expected > F(1, 2)
                moments += 1
    return difference, gate_words, moments


def literal_switch():
    coefficient = F(2, 21325)
    checked = 0
    for spacer, c, tail in product((2, 3, 6, 17), BITS, product(BITS, repeat=2)):
        theta = F(3, 1024**(spacer+1)-1)
        def weight(segment):
            word = (*segment, *tail, 1, 1)
            return trace_chain([mul(private(b, i == len(word)-1), bridge(spacer, int(i == len(word)-1)))
                                for i, b in enumerate(word)])
        ratio = F(weight((1, c, c, 1, 1)), weight((1, c, 1, c, 1)))
        assert abs((ratio-1)/theta - (1-c)*coefficient) <= coefficient/200
        checked += 1
    return checked


def vacancy_controls():
    rates = [F(i+1, 500) for i in range(7)]
    n = len(rates)
    neighbors = [{(i-1) % n, (i+1) % n} for i in range(n)]
    zeta = max(sum(rates[j] for j in near | {i}) for i, near in enumerate(neighbors))
    prices = {}
    for mask in range(1 << n):
        left = {i for i in range(n) if mask >> i & 1}
        weight = F(1)
        while left:
            group = [left.pop()]
            for j in group:
                new = left & neighbors[j]
                group.extend(new)
                left -= new
            weight *= prod(rates[j] for j in group)/(1+sum(group) % 4)
        prices[mask] = weight
    partitions = [sum(w for m, w in prices.items() if m & host == m) for host in range(1 << n)]
    checked = 0
    for host in range(1 << n):
        for v in range(n):
            if host >> v & 1:
                x = partitions[host]/partitions[host ^ (1 << v)]-1
                target = prices[1 << v]
                assert target-6*zeta*rates[v] <= x-x*x/2 <= x <= target+6*zeta*rates[v]
                checked += 1
    return checked


def literal_layout(rng):
    # A fixture compiled with two actual occurrences of every work clause, then renamed and shuffled.
    edges = [(i, i+1) for i in range(6) for _ in range(24)]
    rows, _, parents = body_fixture(7, edges, None, 2, 2, 1027)
    pairs = [(parents[i:i+2], parents[i+1:i+3]) for i in (0, 2, 4)]
    reference = from_planar_clauses(rows, 2, 3, THETA, {0, 1}, pairs)
    stage = reference.local.stage
    marked = set(stage.edge_groups[reference.pairs[0][0]]) | set(stage.edge_groups[reference.pairs[0][1]])
    order, demand = buffered_repetitions(stage.base.groups, stage.base.letters, marked)
    assert sorted(order) == list(range(len(rows)))
    indexed = [stage.base.letters[i] for i in order]
    marks = 0
    for i, key in enumerate(indexed):
        if key[0] in marked and key == indexed[i-1]:
            assert all(stage.base.groups[indexed[j % len(indexed)][0]].kind == "equality"
                       for j in (i-2, i+1))
            marks += 1
    assert marks == 21*len(marked)
    proposal = from_planar_clauses([rows[i] for i in order], 2, demand, THETA, {0, 1}, pairs)
    assert proposal.phase_masses == reference.phase_masses
    marked_contractions = 0
    for _ in range(8):
        st = proposal.local.stage
        h = {i: rng.randrange(2) for i in range(st.count)}
        tau = tuple(rng.randrange(2) for _ in range(st.base.n))
        opened = frozenset(rng.sample(range(len(rows)), 3))
        colors = {v: rng.randrange(3) for j in opened for v in (j, (j+1) % len(rows))}
        fields = [parity_suffix(st.pairs(i, st.tables(i, tau, h, colors, opened)))[0] for i in range(6)]
        paired = proposal.paired_fields(fields)
        direct = sum(prod(p[z] for p, z in zip(paired, word))
                     for word in product(BITS, repeat=3) if sum(word) % 2)
        assert proposal.joins.mass(paired) == direct
        marked_contractions += 1
    return len(rows), marks, marked_contractions


def physical_miniature(rng):
    """Sum literal transfer matrices on a six-edge path, then sample named physical completions."""
    base, old_rows = small(2, {})
    old = dict(zip(base.stage.base.letters, old_rows))
    groups, reads, names, native = [], [], [], []
    cursor = 9
    for e in range(6):
        for j in range(2):
            work = tuple(range(cursor, cursor+5))
            cursor += 5
            rename = {1: e+1, 2: e+2, 3: 8} | dict(zip(base.work_ids[j], work))
            rows = [tuple(rename[abs(v)]*(1 if v > 0 else -1) for v in old[j, s]) for s in range(21)]
            groups.append(base.stage.base.groups[j])
            reads.append((e, e+1))
            names.append(work)
            native.append(rows)
    for i in range(7):
        groups.append(Group("parent", (0,), ((),), (0,)))
        reads.append((i,))
        names.append(())
        native.append([(8, -(i+1))])
    groups.extend((Group("reward", (0,), ((0,), (1,))), Group("probe", (0,), ((),))))
    reads.extend(((), ()))
    names.extend(((cursor,), ()))
    native.extend(([(8, -cursor)], [(8,)]))
    letters = [(g, j) for g, rows in enumerate(native) for j in range(len(rows))]
    ring = DispersedRing(1, groups, letters, len(letters)-1, 3, F(2559, 2560))
    pins = {i: i % 2 for i in range(7)}
    stage = ParentStage(ring, reads, 7, pins)
    body = DecodedGateBody(tuple(range(1, 8)), (8,), tuple(names), stage)
    local = ParityPath(body, ParityStage(stage, {}, 2))
    proposal = PhysicalJoinProposal(local, THETA, {0, 1}, [(0, 1), (2, 3), (4, 5)])
    atoms = {w: 0 for w in product(BITS, repeat=3) if sum(w) % 2}
    original = {(c, flag): mul(private(c, flag), [[x//3 for x in row] for row in bridge(3, int(flag))])
                for c, flag in product(BITS, repeat=2)}

    def add(x, y):
        return [[a+b for a, b in zip(row, col)] for row, col in zip(x, y)]

    for phase in BITS:
        variables = {i+1: b for i, b in pins.items()} | {8: phase}
        fields, suffix = [], IDENTITY
        for g, rows in enumerate(native):
            matrices = [[[0]*3 for _ in range(3)] for _ in BITS]
            for word in groups[g].words:
                bits = variables | dict(zip(names[g], word))
                matrix = IDENTITY
                for row in rows:
                    matrix = mul(matrix, original[holds(row, bits), len(row) == 1])
                y = word[0] if groups[g].kind == "copy" else 0
                matrices[y] = add(matrices[y], matrix)
            if groups[g].kind == "copy":
                fields.append(matrices)
            else:
                suffix = mul(suffix, matrices[0])
        edge_tables = [[add(mul(fields[i][0], fields[i+1][s]), mul(fields[i][1], fields[i+1][1^s]))
                        for s in BITS] for i in range(0, 12, 2)]
        for w in atoms:
            mat = IDENTITY
            for e in range(6):
                mat = mul(mat, edge_tables[e][w[e//2]])
            mat = mul(mat, suffix)
            atoms[w] += sum(mat[j][j] for j in range(3))
    total = sum(atoms.values())
    ref_total = sum(proposal.phase_masses)
    moment = F(0)
    for w, mass in atoms.items():
        raw = sum(stage.reference(b)*prod(pair[z] for pair, z in zip(proposal.phase_fields[b], w))
                  for b in BITS)
        moment += F(mass, total)**2/(raw/ref_total)
    assert moment > 1
    for _ in range(2):
        bits, colors = proposal.draw(rng)
        s = [bits[names[i][0]] ^ bits[names[i+1][0]] for i in range(0, 12, 2)]
        assert s[::2] == s[1::2] and sum(s[::2]) % 2
        assert len(colors) == (ring.spacer+1)*len(letters) and all(c in (0, 1, 2) for c in colors)
    return len(atoms), float(moment-1), 2


def local_bounds():
    c = F(2, 21325)
    for a in (200000, 2**24, 10**100):
        j = 5*(20+a.bit_length())
        theta, zeta, error = locality_error(a, j, j)
        assert zeta < F(1, 16) and error < c*theta/2
        kappa = F(3, 1024**j-1)
        # If n*kappa is small, (1+kappa)^n <= 1/(1-n*kappa).
        assert (a*(7+8*j)+1)*kappa < F(1, 101)
        assert 2*(a*(5+16*j)+1)*kappa < F(1, 2)
        assert (1+kappa)**2-1 < F(1, 64*1024)
    return 3


if __name__ == "__main__":
    rng = Random(726195)
    print("planar pin masses, exact draws, odd faces", join_controls(rng), flush=True)
    print("charged grid words, largest square count, graph edges", grid_controls(rng), flush=True)
    print("native coefficient, literal five-bit words, parity loss shifts", scalar_and_gate_controls(), flush=True)
    print("literal switched traces, induced-host insertions", literal_switch(), vacancy_controls(), flush=True)
    print("physical letters, marked repeat pairs, marked contractions", literal_layout(rng), flush=True)
    print("original-strength locality bounds", local_bounds(), flush=True)
    print("literal join masses, excess full moment, full draws", physical_miniature(rng), flush=True)
