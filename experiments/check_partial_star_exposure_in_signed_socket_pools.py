"""Audit adaptive signed socket exposure, connected row tapes, and undoing switches."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from random import Random

from check_short_boundary_gram_classes import cubic_incidence
from high_girth_near_parity_moments import cubic_cover
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def falling(n, k):
    return 0 if n < k else factorial(n) // factorial(n-k)


def conditional_histories():
    # Distinguishable sockets, with repeated clone labels allowed inside one pool.
    sizes = (4, 3, 2)
    all_draws = tuple(product(*(permutations(range(n)) for n in sizes)))
    nodes = depletion = reverse = both = 0

    def visit(draws, hit, depth, selector):
        nonlocal nodes, depletion, reverse, both
        nodes += 1
        assert len(draws) == prod(factorial(n-len(used)) for n, used in zip(sizes, hit))
        tests = []
        for g, n in enumerate(sizes):
            left = [i for i in range(n) if i not in hit[g]]
            right = [j for j in range(n) if j not in hit[g].values()]
            if not left:
                continue
            take = left[:min(2, len(left))]
            # A discovered clone may have several distinct remaining right sockets.
            allowed = set(right[:max(1, len(right)-1)])
            tests.append((g, take, allowed, Fraction(falling(len(allowed), len(take)),
                                                     falling(len(right), len(take)))))
        predicted = prod(prob for _, _, _, prob in tests)
        actual = sum(all(all(m[g][p] in good for p in take) for g, take, good, _ in tests)
                     for m in draws)
        assert Fraction(actual, len(draws)) == predicted
        depletion += int(any(len(take) > 1 for _, take, _, _ in tests))
        both += int(len(tests) > 1)
        if depth == 6:
            return
        active = [g for g, n in enumerate(sizes) if len(hit[g]) < n]
        group = active[selector % len(active)]
        backwards = (depth + selector) % 2 == 1
        seen = hit[group].values() if backwards else hit[group]
        free = [j for j in range(sizes[group]) if j not in seen]
        address = free[(selector + depth) % len(free)]
        replies = defaultdict(list)
        for matching in draws:
            perm = matching[group]
            reply = perm.index(address) if backwards else perm[address]
            replies[reply].append(matching)
        assert len(replies) == len(free)
        assert all(len(branch)*len(free) == len(draws) for branch in replies.values())
        reverse += int(backwards)
        for reply, branch in replies.items():
            updated = [used.copy() for used in hit]
            x, y = (reply, address) if backwards else (address, reply)
            updated[group][x] = y
            visit(branch, updated, depth+1, selector + 2*group + reply)

    for seed in range(4):
        visit(all_draws, [{}, {}, {}], 0, seed)
    assert depletion and reverse and both
    return len(all_draws), nodes, depletion, reverse, both


BASE = ((1, 2, 3, 4), (-1, -2, -3, -4))
SIGNED_TYPES = tuple(sorted((*BASE[0], *BASE[1])))


def row_sites(labels):
    return [(~i, star[2*j], star[2*j+1]) for i, star in enumerate(labels) for j in range(2)]


def bicycle_witness(rows):
    """Pair at every variable, then use two non-tree edges of a cubic component."""
    incident = defaultdict(list)
    for i, row in enumerate(rows):
        assert len(row) == len(set(row)) == 3
        for site in row:
            incident[site].append(i)
    graph = [[] for _ in rows]
    edge_id = 0
    for group in incident.values():
        assert len(group) % 2 == 0
        for i, j in zip(group[::2], group[1::2]):
            graph[i].append((j, edge_id))
            graph[j].append((i, edge_id))
            edge_id += 1
    parent = {0: None}
    depth = {0: 0}
    seen_edges = set()
    queue = deque([0])
    extra = []
    limit = (len(rows)-1).bit_length()+2
    while len(extra) < 2:
        u = queue.popleft()
        for v, e in graph[u]:
            if e in seen_edges:
                continue
            seen_edges.add(e)
            if v in parent:
                extra.append((u, v))
            elif depth[u] < limit:
                parent[v] = u
                depth[v] = depth[u]+1
                queue.append(v)
    selected = set()
    for pair in extra[:2]:
        for v in pair:
            while v is not None and v not in selected:
                selected.add(v)
                v = parent[v]
    assert max(depth[i] for i in selected) <= limit and len(selected) <= 4*limit+1
    boundary = set()
    occupied = set()
    for i in selected:
        occupied.update(rows[i])
        boundary.symmetric_difference_update(rows[i])
    assert len(boundary) <= len(selected)-2
    assert len(occupied) <= 2*len(selected)-1
    return len(selected), len(boundary)


def components(rows, picked):
    parts = []
    remaining = set(picked)
    while remaining:
        start = min(remaining)
        here = {start}
        remaining.remove(start)
        pending = [start]
        while pending:
            i = pending.pop()
            reached = {j for j in remaining if not set(rows[i]).isdisjoint(rows[j])}
            remaining.difference_update(reached)
            here.update(reached)
            pending.extend(reached)
        parts.append(here)
    return parts


def row_tape(rows, picked):
    """Record a preorder tree: its parent site and one numbered socket identify each child."""
    root = min(picked)
    program = [(None, None, root)]
    pos = {root: 0}

    def descend(parent):
        for child in sorted(picked):
            if child in pos:
                continue
            for site, value in enumerate(rows[parent]):
                if value not in rows[child]:
                    continue
                # At a pivot number its two rows. At an exterior number the + and - sockets.
                port = child % 2 if site == 0 else int(child // 2 >= 2)
                program.append((pos[parent], site, port))
                pos[child] = len(program)-1
                descend(child)
                break

    descend(root)
    assert pos.keys() == picked
    return program


def run_tape(labels, program):
    rows = row_sites(labels)
    root = program[0][2]
    revealed, known, visited = set(), {~(root//2)}, []
    reverse_ports = {(value, int(i >= 2)): (i, port)
                     for i, star in enumerate(labels) for port, value in enumerate(star)}
    hits = 0

    def expose(i, port, from_right):
        nonlocal hits
        if (i, port) in revealed:
            return
        left, right = ~i, labels[i][port]
        source, target = (right, left) if from_right else (left, right)
        assert source in known
        hits += int(target in known)
        known.add(target)
        revealed.add((i, port))

    for parent, site, port in program:
        if parent is None:
            row = root
        elif site == 0:
            row = 2*(visited[parent]//2) + port
        else:
            value = rows[visited[parent]][site]
            star, slot = reverse_ports[value, port]
            expose(star, slot, True)
            row = 2*star + slot//2
        if row in visited:
            return None
        visited.append(row)
        star, pair = divmod(row, 2)
        for slot in (2*pair, 2*pair+1):
            expose(star, slot, False)
    assert len(revealed) == 2*len(visited)
    assert hits == 2*len(visited) + 1 - len(known)
    return set(visited), hits


def literal_controls():
    decks = {}
    tapes, surplus, changed, split, collisions = 0, 0, 0, 0, 0
    bicycles = []
    row_subsets = [set(i for i in range(8) if mask & (1 << i)) for mask in range(1, 256)]
    for bits in product(range(2), repeat=len(SIGNED_TYPES)):
        placements = {g: (flip, 1-flip) for g, flip in zip(SIGNED_TYPES, bits)}
        lift = SocketLift(BASE, 2, 2, placements=placements, by_sign=True)
        labels = tuple(map(tuple, lift.labels))
        rows = row_sites(labels)
        bicycles.append(bicycle_witness(rows))
        parts = [components(rows, selected) for selected in row_subsets]
        for selected, blocks in zip(row_subsets, parts):
            if len(blocks) != 1:
                continue
            program = row_tape(rows, selected)
            found, hits = run_tape(labels, program)
            assert found == selected
            assert hits == 1+2*len(selected)-len(set().union(*(rows[i] for i in selected)))
            tapes += 1
            surplus += int(hits >= 2)
        # A fixed reverse socket selects the negative star at the first exterior.
        # Its second exterior meets the known matching positive exterior with probability 1/2.
        pair = run_tape(labels, [(None, None, 0), (0, 1, 1)])
        assert pair is not None
        collisions += pair[1]
        before = [sum(len(set().union(*(rows[i] for i in part))) for part in blocks)
                  for blocks in parts]
        decks[bits] = (labels, before, tuple(len(blocks) for blocks in parts))
    assert 2*collisions == len(decks)
    for bits, (labels, vertices, counts) in decks.items():
        for col in range(len(SIGNED_TYPES)):
            partner = tuple(1-b if j == col else b for j, b in enumerate(bits))
            after_labels, _, after_counts = decks[partner]
            final = row_sites(after_labels)
            initial = row_sites(labels)
            moved = [sum(x != y for x,y in zip(a,b)) for a,b in zip(initial,final)]
            masks = [sum(1 << (x+4) for x in row) for row in final]
            cuts = [0]
            occupied = [0]
            changes = [0]
            for mask in range(1, 256):
                i = (mask & -mask).bit_length()-1
                cuts.append(cuts[mask & (mask-1)] ^ masks[i])
                occupied.append(occupied[mask & (mask-1)] | masks[i])
                changes.append(changes[mask & (mask-1)] + moved[i])
                q = mask.bit_count()
                boundary = cuts[-1].bit_count()
                t = changes[-1]
                assert 2*vertices[mask-1] <= 3*q + boundary + 2*t
                assert vertices[mask-1] <= occupied[-1].bit_count() + t
                split += int(after_counts[mask-1] == 1 and counts[mask-1] > 1)
                changed += 1
    assert surplus and split
    return len(decks), tapes, surplus, collisions, changed, split, len(bicycles)


def numerical_controls():
    D = 3_571_320
    U, A = 4*D, 48*D
    lower_L, delta_den = (100*D)**4096, (100*D)**64
    assert D**(16*320) <= lower_L
    assert delta_den > U*(2*A)**63
    assert (180*128)**12 * U**16 < lower_L
    assert 1-Fraction(16,320)-Fraction(3,63) > Fraction(9,10)
    assert 2-Fraction(8,320)-Fraction(3,2*63) > Fraction(39,20)
    # Interpolated collision count and the deterministic post-repair threshold.
    tests = 0
    for q in range(1, 257):
        for den in (7, 11, 19, 31):
            theta_q = Fraction(q, den)
            threshold = 1 + (theta_q.numerator+theta_q.denominator-1)//theta_q.denominator
            assert threshold >= Fraction(4,3) + Fraction(2,3)*theta_q
            tests += 1
    return tests, lower_L.bit_length(), Fraction(171,580), Fraction(1,3)


def larger_bicycles():
    examples = []
    for masks in (cubic_incidence()[1], cubic_cover()[0]):
        rows = [tuple(j for j in range(scope.bit_length()) if scope & (1 << j))
                for scope in masks]
        q, boundary = bicycle_witness(rows)
        assert q >= 8 and boundary <= q-2
        examples.append((len(rows), q, boundary))
    for seed in range(8):
        lift = SocketLift(BASE, 64, 8, rng=Random(10_938+seed), by_sign=True)
        rows = row_sites(lift.labels)
        q, boundary = bicycle_witness(rows)
        examples.append((len(rows), q, boundary))
    return examples


if __name__ == "__main__":
    print("Signed bijections, adaptive histories, depletion, reverse and multipool tests",
          conditional_histories())
    print("Literal lifts, connected tapes, multiple hits, known-target hits, switch inequalities, undo splits, bicycles",
          literal_controls())
    print("Collision exponents, minimum replication bits and moment fractions", numerical_controls())
    print("Larger cubic controls and degree-eight signed lifts: rows, certificate size, boundary",
          larger_bicycles())
