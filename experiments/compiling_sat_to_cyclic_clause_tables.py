"""Exhaustive local and exact projected-loss checks for the cyclic Latin SAT compiler."""
from itertools import product


# B and C are distinct coordinate parts even at equal numeric addresses.
HEXAGON = (('B', 0, 0), ('C', 1, 0), ('B', 1, 0),
           ('C', 1, 1), ('B', 0, 1), ('C', 0, 1))
SECOND = tuple((part, x - 1, y - 1) for part, x, y in HEXAGON)
CYCLES = (HEXAGON, SECOND[3:] + SECOND[:3])
PORTS = CYCLES[0] + CYCLES[1]
GUARD = {(0, 0): 0, (1, 0): 1, (0, 1): 2}


def edge(tail, head, tail_bit, head_bit):
    b, c = (tail, head) if tail[0] == 'B' else (head, tail)
    bbit, cbit = (tail_bit, head_bit) if tail[0] == 'B' else (head_bit, tail_bit)
    guard = GUARD[c[1] - b[1], c[2] - b[2]]
    return guard, PORTS.index(b), PORTS.index(c), bbit, cbit


def gadget_edges():
    edges = []
    for cycle in CYCLES:
        for i, tail in enumerate(cycle):
            # The last implication leads to the negation of the starting connector.
            edges.append(edge(tail, cycle[(i + 1) % 6], 1, int(i == 5)))
    assert CYCLES[0][0] == ('B', 0, 0) and CYCLES[1][0] == ('C', 0, 0)
    edges.append(edge(CYCLES[0][0], CYCLES[1][0], 0, 0))
    return edges


EDGES = gadget_edges()


def minimizing_private(rules):
    """Rules specify the two private bits forbidden on currently active edges."""
    return min((sum(private & mask == forbidden for mask, forbidden in rules), private)
               for private in range(1 << 12))


def local_control():
    assert len(set(PORTS)) == 12 and len(EDGES) == 13
    geometric = {(GUARD[cx-bx, cy-by], bi, ci)
                 for bi, (bp, bx, by) in enumerate(PORTS) if bp == 'B'
                 for ci, (cp, cx, cy) in enumerate(PORTS) if cp == 'C' and (cx-bx, cy-by) in GUARD}
    assert geometric == {(g, b, c) for g, b, c, _, _ in EDGES}
    checks = 0
    for enabled in range(8):
        selected = [(b, c, bb, cb) for g, b, c, bb, cb in EDGES if enabled >> g & 1]
        if enabled != 7:
            components = list(range(12))
            for b, c, _, _ in selected:
                old, new = components[b], components[c]
                assert old != new
                components = [new if component == old else component for component in components]
        rules = [((1 << b) | (1 << c), (bb << b) | (cb << c)) for b, c, bb, cb in selected]
        cost, _ = minimizing_private(rules)
        assert cost == int(enabled == 7)
        checks += 1 << 12
    return checks


# These addresses came from a small-prime search. The full-table check below
# revalidates the address identities and every candidate induced adjacency.
D = 193
A = (0, 1, 126, 108)
SHIFTS = (99, 46, 3, 55, 175, 10, 84, 60, 160)
SOURCE = tuple(((0, 1, 2), f) for f in range(8)) + (((0, 2, 3), 5),)


def place(scope, shift):
    a0, a1, a2 = (A[v] for v in scope)
    return tuple((part, (shift + x * (a1 - a0) + y * (a2 - a0) + (a0 if part == 'C' else 0)) % D)
                 for part, x, y in PORTS)


def compile_table(chosen):
    assert D > 1 and all(D % p for p in range(2, int(D ** .5) + 1))
    bounds = [set(A), set(), set()]
    gadgets, special = [], {}
    for gid in chosen:
        scope, f = SOURCE[gid]
        ports = place(scope, SHIFTS[gid])
        assert len(set(ports)) == 12
        for part, site in ports:
            occupied = bounds[1 if part == 'B' else 2]
            assert site not in occupied
            occupied.add(site)
        cells = []
        for g, b, c, bbit, cbit in EDGES:
            i, j = A[scope[g]], ports[b][1]
            assert (i + j) % D == ports[c][1] and (i, j) not in special
            special[i, j] = ((f >> g) & 1) | (bbit << 1) | (cbit << 2)
            cells.append((i, j))
        gadgets.append((scope, f, ports, cells))

    full = []
    pads = 0
    for i, j in product(range(D), repeat=2):
        sites = (i, j, (i + j) % D)
        inactive = [layer for layer, site in enumerate(sites) if site not in bounds[layer]]
        if (i, j) in special:
            assert not inactive
            corner = special[i, j]
        else:
            # An undeclared active-active-active cell would defeat default-zero padding.
            assert inactive
            corner = 1 << inactive[0]
            pads += 1
        assert 0 <= corner < 8
        full.append(corner)
    assert len(full) == D * D and pads == len(full) - 13 * len(chosen)
    return full, gadgets


def projected_gadget(full, scope, f, ports, cells):
    """Reconstruct the constraints from printed corners, independently of their edge orientation."""
    left = {A[v]: g for g, v in enumerate(scope)}
    bpos = {site: k for k, (part, site) in enumerate(ports) if part == 'B'}
    cpos = {site: k for k, (part, site) in enumerate(ports) if part == 'C'}
    restrictions = []
    for i, j in cells:
        corner = full[i * D + j]
        b, c = bpos[j], cpos[(i + j) % D]
        restrictions.append((left[i], corner & 1, (1 << b) | (1 << c),
                             (((corner >> 1) & 1) << b) | (((corner >> 2) & 1) << c)))
    minima = []
    for local in range(8):
        rules = [(mask, bits) for g, bad, mask, bits in restrictions if (local >> g) & 1 == bad]
        cost, private = minimizing_private(rules)
        assert cost == int(local == f)
        minima.append((cost, private))
    return minima


def complete_control(chosen, expected_optimum):
    full, gadgets = compile_table(chosen)
    decoders = [projected_gadget(full, *gadget) for gadget in gadgets]
    optimum = len(gadgets) + 1
    for source_word in range(1 << len(A)):
        a, b, c = ([0] * D for _ in range(3))
        for v, site in enumerate(A):
            a[site] = (source_word >> v) & 1
        raw_cost, projected = 0, 0
        for (scope, f, ports, _), decoder in zip(gadgets, decoders):
            local = sum(((source_word >> v) & 1) << g for g, v in enumerate(scope))
            raw_cost += local == f
            cost, private = decoder[local]
            # Disjoint gadget private sites make this sum a lower bound on all full extensions.
            projected += cost
            for k, (part, site) in enumerate(ports):
                (b if part == 'B' else c)[site] = (private >> k) & 1
        # Evaluate every printed corner on the attaining extension, including every filler cell.
        full_loss = sum(corner == (a[i] | (b[j] << 1) | (c[(i+j) % D] << 2))
                        for i in range(D) for j, corner in enumerate(full[D*i:D*(i+1)]))
        assert projected == raw_cost == full_loss
        optimum = min(optimum, full_loss)
    assert optimum == expected_optimum
    return len(gadgets), len(full), 1 << len(A), optimum


if __name__ == '__main__':
    print(f'{local_control()} local guard/private assignments')
    for chosen, expected in [(range(9), 1), (tuple(range(7)) + (8,), 0)]:
        gadgets, cells, words, optimum = complete_control(chosen, expected)
        print(f'Z/{D}: {gadgets} gadgets, {cells} printed corners, {words} exact projections, optimum {optimum}')
