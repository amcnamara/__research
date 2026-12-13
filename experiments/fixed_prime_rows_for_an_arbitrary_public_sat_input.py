"""Reduce proper 3-SAT to translating a subset of a fixed list of windows.

No solution enters the construction. A separate reader uses signed clauses
alone to recover a Boolean quotient. An actual positive witness is required
to produce a public address. Failure of a heuristic solve is inconclusive.
"""
from collections import Counter, defaultdict
from functools import partial
from itertools import combinations, product

import networkx as nx

from compressed_public_address_on_a_verified_sat_assignment import Selector
from local_prime_equations_for_a_first_public_prism_pair import independent, pins
from recover_a_public_pair_from_five_parallel_planes import center
from recover_noncentral_prime_offsets_from_received_signed_dependencies import normalize
from recovering_prime_labels_from_partial_public_tables import coordinates, finish


def anchor():
    """The local numbering 1..23 is used only when writing the matrix."""
    for k in range(1, 24):
        for i in range(1, k):
            j = i ^ k
            if i < j < k:
                s = (1664525*(i+32*(j+32*k))+1013904223) % (1 << 32)
                yield {i: 1+s % 12, j: 1+(s//12) % 12, k: 1+(s//144) % 12}


def host(n, clauses):
    """All signs of every unordered scope, including absent clauses."""
    if n < 3:
        raise ValueError("use at least three source variables")
    active = {tuple(sorted(row, key=abs)) for row in clauses}
    if any(len(row) != 3 or not all(1 <= abs(x) <= n for x in row)
           or len(set(map(abs, row))) != 3 for row in active):
        raise ValueError("expected proper triples")
    rows, centers = [], []
    copies = defaultdict(list)

    def append(row, h):
        rows.append(row)
        centers.append(h % 13)

    for b, scope in enumerate(combinations(range(1, n+1), 3)):
        base = 47*b
        for row in anchor():
            append({base+i-1: c for i, c in row.items()}, 0)
        for slot in range(24):
            site = base+23+slot
            for j, h in ((2*slot, 2), (2*slot+1, -1)):
                left = base+7+j % 8
                right = base+15+(j+j//8) % 8
                append({site: 1, left: 1, right: 1}, h)
            tag = (7+(2*slot+4+slot//4) % 8 if slot < 8 else
                   (0, 1, 2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 6, 0, 1, 0)[slot-8])
            copies[scope[slot//8]].append((site, base+tag))
        for j, s in enumerate(product((-1, 1), repeat=3)):
            row = {base+23+8*u+j: x % 13 for u, x in enumerate(s)}
            clause = tuple(x*y for x, y in zip(s, scope))
            append(row, 2+int(clause in active)-s.count(-1))
    for series in copies.values():
        for (x, tag), (y, _) in zip(series, series[1:]+series[:1]):
            append({x: 1, y: 12, tag: 1}, 2)
    return rows, centers


def grouped_word(n, assignment):
    """Forward lift of a known Boolean source word, before printing."""
    return tuple(v for scope in combinations(range(1, n+1), 3)
                 for v in [0]*23+[assignment[x] for x in scope for _ in range(8)])


def satisfied(row, x, h):
    return (sum(a*x[i] for i, a in row.items())-h+2) % 13 < 5


def quotient(clauses):
    """Read the Boolean core up to independent negations and a permutation.

    Success means a set of proposed restrictions and maps. Their completeness
    is proved only on host() images. The final literal check is unconditional.
    """
    chart = coordinates(clauses, retain=center,
                        normalize=partial(normalize, minimum=13))
    if chart is None or chart[0] != 13:
        return None
    degree = Counter(i for row in chart[-1] for i in row if i)
    if set(degree.values()) != {5, 13, 14} or len(degree) != len(chart[1]):
        return None
    low = {i for i, d in degree.items() if d == 5}
    high = degree.keys()-low
    basis = independent((dict(r) for r in chart[-1] if low.isdisjoint(r)), 13)
    if basis.keys() != high:
        return None
    fixed = {0: 1}
    for i, row in sorted(basis.items()):
        fixed[i] = -sum(a*fixed.get(j, 0) for j, a in row.items()) % 13

    options = {i: set(range(13)) for i in low}
    remaining = []
    for row in chart[-1]:
        live = tuple(i for i in row if i in low)
        c = sum(a*fixed.get(i, 0) for i, a in row.items())
        if len(live) == 1:
            i, = live
            options[i] &= {v for v in range(13) if (c+row[i]*v+2) % 13 < 5}
        elif live:
            remaining.append((live, row, c))
    if any(len(d) != 2 for d in options.values()):
        return None
    digits = {i: sorted(d) for i, d in options.items()}

    implication = nx.DiGraph()
    implication.add_nodes_from((i, s) for i in low for s in (0, 1))
    forbidden = []
    for live, row, c in remaining:
        bad = []
        for t in product((0, 1), repeat=len(live)):
            if (c+sum(row[i]*digits[i][s] for i, s in zip(live, t))+2) % 13 >= 5:
                bad.append(t)
        if len(live) == 2 and len(bad) == 1:
            x, y = live
            (u, v), = bad
            implication.add_edge((x, u), (y, 1-v))
            implication.add_edge((y, v), (x, 1-u))
        elif len(live) == 3 and len(bad) <= 1:
            if bad:
                forbidden.append(tuple(zip(live, bad[0])))
        else:
            return None

    # The SCCs come in complementary pairs. Index each pair just once.
    components = list(nx.strongly_connected_components(implication))
    signed = {}
    count = 0
    for group in components:
        if next(iter(group)) in signed:
            continue
        count += 1
        for i, bit in group:
            if (i, 1-bit) in signed:
                return None
            signed[i, bit], signed[i, 1-bit] = count, -count
    if not all(signed[a] == signed[b] for a, b in implication.edges()):
        return None
    core = [tuple(-signed[a] for a in t) for t in forbidden]
    if any(len(set(map(abs, row))) != 3 for row in core):
        return None
    return chart, fixed, digits, signed, count, core


def expand(clauses, view, source):
    """Lift one quotient word and score every signed row."""
    chart, fixed, digits, signed, count, core = view
    if any(source.get(i) not in (0, 1) for i in range(1, count+1)):
        return None
    if any(not any(source[abs(x)] == int(x > 0) for x in row) for row in core):
        return None
    point = dict(fixed)
    for i in digits:
        x = signed[i, 1]
        point[i] = digits[i][int(source[abs(x)] == int(x > 0))]
    return finish(clauses, chart, [{i: 1, 0: -v % 13} for i, v in point.items() if i])


def solve(clauses):
    """Polynomial special case: seven corners determine each source bit."""
    clauses = tuple(map(tuple, clauses))
    view = quotient(clauses)
    if view is None:
        return None
    source = pins(view[-1])
    if source is None:
        return None
    return expand(clauses, view, source)


def proposal(clauses, sign):
    if sign not in (0, 1):
        raise ValueError("public sign")
    clauses = tuple(map(tuple, clauses))
    word = solve(clauses)
    return None if word is None else Selector(word, clauses, sign)
