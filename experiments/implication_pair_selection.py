"""Exact checks for the implication-core reduction on proper signed ternaries."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random


def passes(word, literals):
    return any((abs(lit) in word) == (lit > 0) for lit in literals)


def groups(n, pairs):
    adjacency = {v*s: [] for v in range(1, n+1) for s in (1, -1)}
    reverse = {v: [] for v in adjacency}
    for a, b in pairs:
        for u, v in ((-a, b), (-b, a)):
            adjacency[u].append(v)
            reverse[v].append(u)
    order = []
    seen = set()
    for start in adjacency:
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(adjacency[start]))]
        while stack:
            u, nbrs = stack[-1]
            v = next(nbrs, None)
            if v is None:
                order.append(u)
                stack.pop()
            elif v not in seen:
                seen.add(v)
                stack.append((v, iter(adjacency[v])))
    idx = {}
    for start in reversed(order):
        if start in idx:
            continue
        label = len(idx)
        idx[start] = label
        stack = [start]
        while stack:
            for v in reverse[stack.pop()]:
                if v not in idx:
                    idx[v] = label
                    stack.append(v)
    return idx


def solve_binary(n, pairs, pins=()):
    constraints = pairs + [(v, v) for v in pins]
    idx = groups(n, constraints)
    if any(idx[v] == idx[-v] for v in range(1, n+1)):
        return None
    result = {v for v in range(1, n+1) if idx[v] > idx[-v]}
    assert all(passes(result, row) for row in constraints)
    return result


def components(n, rows, all_pairs=False):
    pairs = ([p for row in rows for p in combinations(row, 2)]
             if all_pairs else [row[:2] for row in rows])
    idx = groups(n, pairs)
    return {i: idx[i] for i in range(1, n+1) if idx[i] == idx[-i]}


def exterior(n, rows):
    core = components(n, rows)
    background, active = [], []
    weights = Counter()
    for a, b, c in rows:
        ca, cb = core.get(abs(a)), core.get(abs(b))
        if ca is not None and cb is not None:
            assert ca == cb
            active.append((a, b, c))
            if abs(c) not in core:
                weights[c] += 1
        elif ca is None and cb is None:
            background.append((a, b))
        else:
            literal = a if ca is None else b
            background.append((literal, literal))
    assert solve_binary(n, background) is not None
    mandatory = {p for p in weights if solve_binary(n, background, [p]) is None}
    edges = [(p, q) for p, q in combinations(set(weights)-mandatory, 2)
             if p != -q and solve_binary(n, background, [p, q]) is None]
    return core, background, active, weights, mandatory, edges


def min_cover(edges, weights):
    if not edges:
        return set()
    choices = []
    for v in edges[0]:
        rest = [edge for edge in edges if v not in edge]
        chosen = {v} | min_cover(rest, weights)
        choices.append(chosen)
    return min(choices, key=lambda choice: sum(weights[v] for v in choice))


def word_list(sites):
    return [{v for v, bit in zip(sites, bits) if bit} for bits in product((0, 1), repeat=len(sites))]


def maximal(table):
    return {s: w for s, w in table.items() if not any(s < t for t in table)}


def conformal(table):
    return all(any(((a & b) | (b & c) | (a & c)) <= t for t in table)
               for a, b, c in combinations_with_replacement(table, 3))


def join(n, rows, allow_branch=False, relax=False, keep_exterior=False, loss_budget=0):
    core, background, active, weights, required, edges = exterior(n, rows)
    dropped = set() if keep_exterior else required | min_cover(edges, weights)
    price = sum(weights[v] for v in dropped)
    kept = [row for row in active if row[2] not in dropped]
    # Use tuples so exterior singletons cannot coincide with a core index.
    def block(v):
        return ('core', core[v]) if v in core else ('port', v)

    sites = defaultdict(set)
    for v in core:
        sites[block(v)].add(v)
    local = defaultdict(list)
    sides = defaultdict(list)
    claims = 0
    binary = []
    for row in kept:
        a, b, c = row
        source, target = block(abs(a)), block(abs(c))
        if source == target:
            local[source].append(row)
            continue
        sites[target].add(abs(c))
        sides[source].append((claims+1, (a, b)))
        sides[target].append((claims+2, (c,)))
        binary.append((claims+1, claims+2))
        claims += 2
    soft = list(binary)
    binary.clear()
    if keep_exterior:
        def external_lit(lit):
            return (claims+abs(lit))*(1 if lit > 0 else -1)
        binary.extend((external_lit(a), external_lit(b)) for a, b in background)
        for key, entries in sides.items():
            if key[0] == 'port':
                binary.extend((-i, external_lit(pred[0])) for i, pred in entries)
    tables = {}
    exceptional = []
    for key, here in sites.items():
        words = [w for w in word_list(sorted(here)) if all(passes(w, row) for row in local[key])]
        table = {frozenset(i for i, pred in sides[key] if passes(w, pred)): w for w in words}
        table = maximal(table)
        tables[key] = table
        if not table:
            return None, price, tables, exceptional
        if not conformal(table):
            exceptional.append(key)
        ids = [i for i, _ in sides[key]]
        for i in ids:
            if all(i not in s for s in table):
                binary.append((-i, -i))
        for i, j in combinations(ids, 2):
            if not any(i in s and j in s for s in table):
                binary.append((-i, -j))
    if exceptional and not (allow_branch or relax):
        return None, price, tables, exceptional
    branches = ([] if relax else exceptional)
    for chosen in product(*(tables[key] for key in branches)):
        pins = [-i for key, support in zip(branches, chosen) for i, _ in sides[key] if i not in support]
        # Small finite control enumerates deletions of soft clauses only.
        nlogic = claims + (n if keep_exterior else 0)
        selected = None
        for skip in combinations(range(len(soft)), min(loss_budget, len(soft))):
            selected = solve_binary(nlogic, binary+[p for i,p in enumerate(soft) if i not in skip], pins)
            if selected is not None:
                break
        if selected is None:
            continue
        if relax:
            return selected, price, tables, exceptional
        chosen_word = set()
        for key, table in tables.items():
            requests = {i for i, _ in sides[key] if i in selected}
            chosen_word.update(next(w for s, w in table.items() if requests <= s))
        retained = [v for v in weights if v not in dropped and passes(chosen_word, [v])]
        if keep_exterior:
            ext = {v for v in range(1, n+1) if claims+v in selected}
        else:
            ext = solve_binary(n, background, retained)
        assert ext is not None
        full = (chosen_word & set(core)) | (ext - set(core))
        assert sum(not passes(full, row) for row in rows) <= price+loss_budget
        return full, price, tables, exceptional
    return None, price, tables, exceptional


def badrow(sites, forbidden, pair):
    lits = [(-v if (forbidden >> j) & 1 else v) for j, v in enumerate(sites)]
    i, j = pair
    return lits[i], lits[j], lits[3-i-j]


def complete_cell(sites, literals):
    rows = [badrow(sites, f, p) for f, p in zip((0, 3, 5, 6, 7),
            ((0, 1), (0, 2), (0, 1), (0, 1), (0, 2)))]
    for i, lit in enumerate(literals):
        other = [s for j, s in enumerate(sites) if j != i]
        rows.append((*other, lit))
    return rows


def complete_control():
    sites = (4, 5, 6)
    rows = complete_cell(sites, (1, 2, 3))
    assert len(set(components(6, rows).values())) == 1 and set(components(6, rows)) == set(sites)
    checks = 0
    for signs in product((1, -1), repeat=3):
        clause = tuple(s*i for i, s in enumerate(signs, 1))
        rows = complete_cell(sites, clause)
        for roots in word_list([1, 2, 3]):
            costs = [sum(not passes(roots | w, row) for row in rows) for w in word_list(sites)]
            assert min(costs) == int(not passes(roots, clause))
            checks += len(costs)
    # All eight ternary signs exclude all old words; the pair-only join accepts.
    multiple = []
    for j in range(8):
        old = badrow((1, 2, 3), j, (0, 1))
        multiple.extend(complete_cell(tuple(range(4+3*j, 7+3*j)), old))
    relaxed, price, tables, exceptional = join(27, multiple, relax=True)
    assert relaxed is not None and price == 0 and len(exceptional) == 8
    assert all(len(tables[key]) == 3 and all(len(s) == 2 for s in tables[key]) for key in exceptional)
    # Exact branching on the seven-block isolated YES; test the complete NO by
    # its eight possible exterior words instead of expanding 3^8 large joins.
    word, price, _, _ = join(24, multiple[:-8], allow_branch=True)
    assert word is not None and price == 0
    for roots in word_list([1, 2, 3]):
        assert sum(min(sum(not passes(roots | w, row) for row in multiple[8*j:8*j+8])
                       for w in word_list(list(range(4+3*j, 7+3*j)))) for j in range(8)) == 1
    return checks


def torus(side, frustrated=False):
    rng = Random(291)
    phase = [[rng.randrange(2) for _ in range(2)] for _ in range(side**2)]
    rows = []
    for g in range(side**2):
        a, b, o, d, e = range(5*g+1, 5*g+6)
        rows.extend(badrow((a, b, o), f, p) for f, p in zip((3, 4, 5, 6),
                    ((0, 2), (0, 1), (0, 2), (0, 1))))
        for u, v, spare in ((a, d, b), (b, e, a)):
            rows.extend(badrow((u, v, spare), f, (0, 1)) for f in (1, 2, 5, 6))
        x, y = g % side, g // side
        for axis, h in enumerate(((x+1) % side + side*y, x+side*((y+1) % side))):
            for j, (u, copy) in enumerate(((a, d), (b, e))):
                v = 5*h+1+j
                flip = phase[g][j] ^ phase[h][j] ^ (frustrated and (g, axis, j) == (0, 0, 0))
                lit = -v if flip else v
                rows.extend(((u, copy, -lit), (-u, -copy, lit)))
    return rows


def cover_check():
    # Three exposed requests share a signed 2SAT exterior with a cost-two
    # conflict and an impossible singleton. The third blockers are fresh.
    rows = complete_cell((1, 2, 3), (4, 5, 6))
    rows += [(1, 2, 4), (1, 3, 5), (-4, -5, 7), (-6, 8, 7), (-6, -8, 7)]
    n = 8
    core, bg, active, weights, required, edges = exterior(n, rows)
    assert required == {6} and set(map(frozenset, edges)) == {frozenset((4, 5))}
    cover = required | min_cover(edges, weights)
    asserted = sum(weights[v] for v in cover)
    assert asserted == 3
    feasible = [w for w in word_list(sorted(set(range(1, n+1))-set(core))) if all(passes(w, b) for b in bg)]
    for choice in word_list(sorted(weights)):
        requests = [v for v in weights if v in choice]
        if not (set(requests) & cover):
            assert any(all(passes(w, [r]) for r in requests) for w in feasible)
    kept = [r for r in active if r[2] not in cover]
    for w in word_list(range(1, n+1)):
        requests = [v for v in weights if v not in cover and passes(w, [v])]
        ext = solve_binary(n, bg, requests)
        full = (w & set(core)) | (ext-set(core))
        assert sum(not passes(full, r) for r in rows) <= sum(not passes(w, r) for r in kept) + asserted
    joined, _, _, _ = join(n, rows, allow_branch=True, keep_exterior=True)
    assert joined is not None and all(passes(joined, row) for row in rows)
    # In the next instance any O-compatible word pays at least one. In the
    # original formula the omitted third literal can release all these pins.
    rows = complete_cell((1, 2, 3), (4, 5, 6))
    for v in (4, 5, 6):
        rows += [(-v, 7, 8), (-v, -7, 8)]
    joined, _, _, _ = join(n, rows, allow_branch=True, keep_exterior=True)
    assert joined is None
    joined, _, _, _ = join(n, rows, allow_branch=True, keep_exterior=True, loss_budget=1)
    assert joined is not None and sum(not passes(joined, row) for row in rows) == 1
    assert any(all(passes(w, row) for row in rows) for w in word_list(range(1, n+1)))
    return asserted


if __name__ == '__main__':
    checks = complete_control()
    price = cover_check()
    print(f"Eight-row gap image: {checks} local costs, eight nonconformal triples on NO, "
          "zero exterior price, pair relaxation accepts and true minimum is one.")
    print(f"All 256 lifts on a signed exterior conflict of minimum universal price {price}. Joint exterior tests separate exact costs zero and one.")
    for side in (3, 8):
        for bad in (False, True):
            rows = torus(side, bad)
            n = 5*side**2
            w, cost, tables, exceptional = join(n, rows)
            assert (w is None) == bad and cost == 0 and not exceptional
            assert len(tables) == side**2 and all(len(t) == 4 for t in tables.values())
            assert len(set(components(n, rows, True).values())) == 1
            if w is not None:
                first_misses = sum(not passes(w, row[:2]) for row in rows)
                assert first_misses >= side**2 and all(passes(w, row) for row in rows)
        print(f"{side}x{side} nonlinear torus: {len(rows)} ternaries, {side**2} conformal "
              "four-support cores vs one all-pairs core; YES/NO both correct.")
