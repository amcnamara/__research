"""Check the two-shore girth estimate and the exact length of native parity contradictions."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from public_pauli_labels_on_folded_sat_stars import native_pauli_extension
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from rounding_named_pauli_clause_measurements import multiply
from short_parity_proofs_on_pauli_labelled_stars import masked_equation, target


def mask_list(decorated):
    return ((7, 7, 7, 7, 4) + ((5, 5) if decorated else ())) * 3 + (3,) * 4


def graph_girth(graph):
    shortest = None
    for root in graph:
        depths = {root: 0}
        todo = deque([(root, None)])
        while todo:
            node, parent = todo.popleft()
            for neighbor in graph[node]:
                if neighbor == parent:
                    continue
                if neighbor not in depths:
                    depths[neighbor] = 1 + depths[node]
                    todo.append((neighbor, node))
                else:
                    length = 1 + depths[node] + depths[neighbor]
                    shortest = length if shortest is None else min(shortest, length)
    return shortest


def socket_bound(rows, horizon):
    """A set of selected rows measured on the actual pivot/exterior graph."""
    pivots, exterior = Counter(), Counter()
    graph = defaultdict(set)
    for pivot, left, right in rows:
        pivot, left, right = map(abs, (pivot, left, right))
        pivots[pivot] += 1
        for site in (left, right):
            assert site not in graph[pivot]
            exterior[site] += 1
            graph[pivot].add(site)
            graph[site].add(pivot)
    count = len(rows)
    odd = sum(n % 2 for n in (*pivots.values(), *exterior.values()))
    selected = sum(len(neighbors) for neighbors in graph.values()) // 2
    assert selected == 2 * count
    assert 2 * len(graph) <= 3 * count + odd
    if odd >= count:
        return False, False
    # Prune the two-core and compare its two empirical excess degrees.
    core = {v: set(adj) for v, adj in graph.items()}
    leaves = deque(v for v in core if len(core[v]) < 2)
    while leaves:
        v = leaves.popleft()
        if v not in core:
            continue
        for u in core.pop(v):
            core[u].remove(v)
            if len(core[u]) == 1:
                leaves.append(u)
    a, b = len(set(core) & pivots.keys()), len(set(core) & exterior.keys())
    edges = sum(map(len, core.values())) // 2
    assert edges-a-b >= selected-len(graph) and min(a, b) > 0
    rho = Fraction(odd, count)
    gain = (Fraction(edges, a)-1)*(Fraction(edges, b)-1)
    floor = (3-rho)/(1+rho)
    assert gain >= floor
    assert a >= gain**(horizon//4)
    assert count >= 2*floor**(horizon//4)/(1+rho)
    if odd == 0:
        assert count >= 4*3**(horizon//4)-2
    return True, odd == 0


def all_subsets():
    tested = dense = even = 0
    base = ((1, 2, 3, 4), (-1, -2, -3, -4))
    for k in range(8):
        lift = SocketLift(base, 3, 2, by_sign=True, rng=Random(109+k))
        rows = []
        for i, (_, sites) in enumerate(lift.materialize()):
            rows.extend([(100+i, *sites[:2]), (-(100+i), *sites[2:])])
        girth = graph_girth(lift.graph)
        for mask in range(1, 1 << len(rows)):
            subset = [row for i, row in enumerate(rows) if mask >> i & 1]
            d, z = socket_bound(subset, girth-1)
            tested += 1
            dense += d
            even += z
    assert even and dense > even
    return tested, dense, even


def mermin_cover(sheets, width=35):
    """Odd cyclic covers of the six Pauli square lines, with a designated pivot matching."""
    grid = (('XI', 'IX', 'XX'), ('IZ', 'ZI', 'ZZ'), ('XZ', 'ZX', 'YY'))
    operators = {}
    for i, j, layer in product(range(3), range(3), range(sheets)):
        w = grid[i][j]
        x = sum(1 << k for k, v in enumerate(w) if v in 'XY')
        z = sum(1 << k for k, v in enumerate(w) if v in 'YZ')
        operators[1+(3*i+j)*sheets+layer] = (x << width | z, 0)
    def name(i, j, a):
        return 1+(3*i+j)*sheets+(a % sheets)
    clauses = []
    for side, bank, layer in product(range(2), range(3), range(sheets)):
        indices = [bank, (bank+1) % 3, (bank+2) % 3]
        if side == 0:
            row = [name(bank, j, layer) for j in indices]
        else:
            row = [name(i, bank, layer-i*bank) for i in indices]
        a,b,c = [operators[v][0] for v in row]
        assert a ^ b == c
        if multiply(a,b,width) == 0:
            row[-1] = -row[-1]
        clauses.append(tuple(row))
    return clauses, operators


def literal_projection():
    """Shortest local parity sums with all private names eliminated, including an unpinned anchor."""
    patterns = states = 0
    rng = Random(3901)
    for signs in product((1, -1), repeat=3):
        old = tuple(v*s for v,s in enumerate(signs,1))
        for decorated, hidden in product((False, True), repeat=2):
            anchor,end,blocks = print_native((old,), decorated)
            names = list(range(end+1))
            flips = set()
            if hidden:
                perm = names[1:]
                rng.shuffle(perm)
                names[1:] = perm
                flips = {v for v in range(1,end+1) if rng.getrandbits(1)}
            def image(literal):
                v = abs(literal)
                return -names[v] if (literal < 0) ^ (v in flips) else names[v]
            equations = []
            for row, mask in zip(blocks[0], mask_list(decorated), strict=True):
                order = [0,1,2]
                if hidden:
                    rng.shuffle(order)
                transported = tuple(image(row[j]) for j in order)
                newmask = sum((mask >> j & 1) << i for i,j in enumerate(order))
                sites, phase = masked_equation(transported, newmask)
                equations.append(sum(1 << v for v in sites) | phase)
            rng.shuffle(equations)
            lengths = {0: 0}
            for eq in equations:
                after = dict(lengths)
                for word, cost in lengths.items():
                    nxt = word ^ eq
                    after[nxt] = min(after.get(nxt, len(equations)+1), cost+1)
                lengths = after
            old_sites = sum(1 << names[v] for v in (1,2,3))
            keep = old_sites | (1 << names[anchor]) | 1
            projected = {w:c for w,c in lengths.items() if w & ~keep == 0}
            assert projected == {0:0, old_sites | target(tuple(map(image,old))):4}
            patterns += 1
            states += len(lengths)
    return patterns, states


def full_cover_controls():
    records = []
    for size in (1,3,5):
        rows, operators = mermin_cover(size)
        graph = defaultdict(set)
        incident = defaultdict(list)
        for i, row in enumerate(rows):
            p, a, b = map(abs,row)
            for v in (a,b):
                graph[p].add(v)
                graph[v].add(p)
            for lit in row:
                incident[abs(lit)].append(i)
        # With exactly two occurrences per name, a zero boundary is a union of row components.
        assert all(len(v) == 2 for v in incident.values())
        seen = {0}
        todo = [0]
        while todo:
            i = todo.pop()
            for lit in rows[i]:
                for j in incident[abs(lit)]:
                    if j not in seen:
                        seen.add(j)
                        todo.append(j)
        assert len(seen) == len(rows) and sum(map(target,rows)) % 2
        g = graph_girth(graph)
        assert socket_bound(rows, g-1) == (True, True)
        counts = []
        for decorated in (False, True):
            raw, _, masks = native_pauli_extension(rows, operators, 35, decorated)
            stride = 7 if decorated else 5
            length = 25 if decorated else 19
            chosen = [k*length+off for k in range(len(rows)) for off in (0,stride,2*stride,3*stride)]
            syndrome = 0
            for i in chosen:
                names, parity = masked_equation(raw[i], masks[i])
                syndrome ^= sum(1 << v for v in names) | parity
            assert syndrome == 1 and len(chosen) == 4*len(rows)
            counts.append(len(raw))
        records.append((size,g,len(rows),4*len(rows),*counts))
    return records


if __name__ == '__main__':
    print("Actual signed-socket subsets, dense cores and zero boundaries", all_subsets())
    print("Signed and permuted mask blocks and shortest-sum states", literal_projection())
    print("Odd square covers, socket girths, two shortest contradictions, printed rows", full_cover_controls())
