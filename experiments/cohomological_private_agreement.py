"""Check wildcard completion, three-bit clause conversion, and local pushforwards."""
from itertools import product, combinations
from collections import defaultdict
from random import Random


def encode(sides, conflicts):
    clauses = []
    indicators = []
    bit_functions = []
    for side_number, (p, edges, demands) in enumerate(sides):
        groups = []
        for e in range(len(edges)):
            bits = []
            for value in range(p + 1):
                bit_functions.append((side_number, e, {value}))
                bits.append(len(bit_functions))
            groups.append(bits)
            clauses.extend([[-a, -b] for a, b in combinations(bits, 2)])
            if p == 2:
                clauses.append(bits)
            else:
                bit_functions.append((side_number, e, {2, 3}))
                selector = len(bit_functions)
                clauses.extend(([bits[0], bits[1], selector], [-selector, bits[2], bits[3]]))
        indicators.append(groups)
        for v, demand in enumerate(demands):
            row = [(e, int(u == v) - int(w == v))
                   for e, (u, w) in enumerate(edges) if v in (u, w)]
            for values in product(range(p), repeat=len(row)):
                if (sum(x * sign for x, (_, sign) in zip(values, row)) - demand) % p:
                    clauses.append([-groups[e][x] for x, (e, _) in zip(values, row)])
    for e, f in conflicts:
        clauses.append([-indicators[0][e][-1], -indicators[1][f][-1]])
    return clauses, bit_functions


def split_occurrences(clauses):
    uses = defaultdict(list)
    expanded = []
    origin = {}
    for clause in clauses:
        for _ in range(3):
            copy = []
            for lit in clause:
                name = len(origin) + 1
                origin[name] = abs(lit)
                uses[abs(lit)].append(name)
                copy.append(name if lit > 0 else -name)
            expanded.append(copy)
    for group in uses.values():
        for u, v in zip(group, group[1:] + group[:1]):
            expanded.append([-u, v])
    return origin, expanded


def recover(mixed):
    # In this cubic subclass all mixed-sign binary clauses are the copy implications.
    successor = {}
    body = []
    for clause in mixed:
        if len(clause) == 2 and min(clause) < 0 < max(clause):
            successor[-min(clause)] = max(clause)
        else:
            body.append(clause)
    unseen = set(successor)
    owner = {}
    while unseen:
        root = min(unseen)
        current = root
        while current in unseen:
            unseen.remove(current)
            owner[current] = root
            current = successor[current]
        assert current == root
    collapsed = {frozenset(owner[abs(l)] if l > 0 else -owner[-l] for l in c) for c in body}
    positive = [s for s in collapsed if len(s) == 3 and min(s) > 0]
    split = [s for s in collapsed if len(s) == 3 and sum(l < 0 for l in s) == 1]
    domains = []
    for clause in split:
        selector = -min(clause)
        head = next(s for s in positive if selector in s)
        positive.remove(head)
        domains.append((3, (head - {selector}) | {l for l in clause if l > 0}))
    domains.extend((2, s) for s in positive)
    variable = {bit: i for i, (_, group) in enumerate(domains) for bit in group}
    triples = [[-l for l in s] for s in collapsed if len(s) == 3 and max(s) < 0]
    numerics = {bit for c in triples for bit in c}
    wildcard = {i: next(iter(group - numerics)) for i, (_, group) in enumerate(domains)}
    number = {}
    for _, group in domains:
        for idx, bit in enumerate(sorted(group & numerics)):
            number[bit] = idx
    bad = defaultdict(set)
    for c in triples:
        c.sort(key=variable.__getitem__)
        bad[tuple(variable[bit] for bit in c)].add(tuple(number[bit] for bit in c))
    rows = []
    for scope, banned in bad.items():
        p = domains[scope[0]][0]
        patterns = list(product(range(p), repeat=3))
        for last in product(range(1, p), repeat=2):
            weights = (1,) + last
            for rhs in range(p):
                test = {x for x in patterns if
                        (sum(a * b for a, b in zip(weights, x)) - rhs) % p}
                if test == banned:
                    rows.append((scope, p, weights, rhs))
                    break
            else:
                continue
            break
        else:
            raise AssertionError("invalid row")
    incident = defaultdict(list)
    for i, (scope, _, weights, _) in enumerate(rows):
        for e, weight in zip(scope, weights):
            incident[e].append((i, weight))
    scale = {}
    totals = []
    for root in range(len(rows)):
        if root in scale:
            continue
        todo = [root]
        scale[root] = 1
        total = 0
        while todo:
            i = todo.pop()
            scope, p, weights, rhs = rows[i]
            total += scale[i] * rhs
            for e, a in zip(scope, weights):
                assert len(incident[e]) == 2
                j, b = next(item for item in incident[e] if item[0] != i)
                expected = (-scale[i] * a * pow(b, -1, p)) % p
                if j not in scale:
                    scale[j] = expected
                    todo.append(j)
                assert scale[j] == expected
        totals.append((p, total % p))
    cross = set()
    for s in collapsed:
        if len(s) == 2 and max(s) < 0:
            a, b = [-l for l in s]
            if variable[a] != variable[b]:
                assert a == wildcard[variable[a]] and b == wildcard[variable[b]]
                cross.add(s)
    return len(domains), totals, len(cross)


def valid_side(p, edges, demands, values):
    for v, b in enumerate(demands):
        incident = [(a, int(u == v) - int(w == v))
                    for (u, w), a in zip(edges, values) if v in (u, w)]
        if not any(a == p for a, _ in incident):
            if (sum(a * sign for a, sign in incident) - b) % p:
                return False
    return True


def side_completes(p, edges, demands, pins, forbidden):
    net = list(demands)
    lost = set()
    adjacent = [set() for _ in demands]
    candidates = set()
    for e, (u, v) in enumerate(edges):
        if e in pins:
            if pins[e] == p:
                if e in forbidden:
                    return False
                lost.update((u, v))
            else:
                net[u] -= pins[e]
                net[v] += pins[e]
        else:
            adjacent[u].add(v)
            adjacent[v].add(u)
            if e not in forbidden:
                candidates.update((u, v))
    unseen = set(range(len(net)))
    while unseen:
        todo = [next(iter(unseen))]
        component = set(todo)
        while todo:
            v = todo.pop()
            new = adjacent[v] - component
            todo.extend(new)
            component.update(new)
        unseen -= component
        if not component & lost and sum(net[v] for v in component) % p:
            if not component & candidates:
                return False
    return True


def rectangle_solver(sides, rectangles, pins):
    for bits in product(range(2), repeat=len(rectangles)):
        banned = [set(), set()]
        for bit, rect in zip(bits, rectangles):
            banned[bit].update(rect[bit])
        if all(side_completes(*side, pin, ban)
               for side, pin, ban in zip(sides, pins, banned)):
            return True
    return False


def main():
    rng = Random(7122)
    edges = [(0, 1), (1, 2), (2, 0)]
    trials = 0
    for _ in range(210):
        sides = [(p, edges, [rng.randrange(p) for _ in range(3)]) for p in (2, 3)]
        rectangles = [tuple({i for i in range(3) if rng.randrange(2)} for _ in range(2))
                      for _ in range(rng.randrange(4))]
        pins = [{i: rng.randrange(p+1) for i in range(3) if rng.randrange(3) == 0}
                for p in (2, 3)]
        candidates = []
        for (p, eds, b), fixed in zip(sides, pins):
            candidates.append([a for a in product(range(p+1), repeat=len(eds))
                               if all(a[i] == x for i, x in fixed.items())
                               and valid_side(p, eds, b, a)])
        expected = any(all(not (any(a[i] == 2 for i in left) and
                                    any(b[i] == 3 for i in right))
                           for left, right in rectangles)
                       for a, b in product(*candidates))
        assert rectangle_solver(sides, rectangles, pins) == expected
        trials += 1

    # Full four-vertex cubic incidence instance and one removed cross conflict.
    edges = list(combinations(range(4), 2))
    sides = [(p, edges, [1, 0, 0, 0]) for p in (2, 3)]
    cross = set(product(range(6), repeat=2))
    checked = 0
    for conflicts in (cross, cross - {(2, 3)}):
        formula, local = encode(sides, conflicts)
        origin, mixed = split_occurrences(formula)
        names = list(range(1, len(origin) + 1))
        rng.shuffle(names)
        renamed = [[names[abs(l)-1] if l > 0 else -names[abs(l)-1] for l in c] for c in mixed]
        rng.shuffle(renamed)
        groups, totals, count = recover(renamed)
        assert groups == 12 and count == len(conflicts)
        assert len(totals) == 2 and all(value != 0 for _, value in totals)
        # Try every numeric assignment on each side; product search uses the star masks.
        patterns = []
        representatives = []
        for p, eds, demand in sides:
            witnesses = {sum(1 << i for i, v in enumerate(a) if v == p): a
                         for a in product(range(p+1), repeat=len(eds))
                         if valid_side(p, eds, demand, a)}
            patterns.append(witnesses.keys())
            representatives.append(witnesses)
        pair = next(((a,b) for a,b in product(*patterns)
                     if all(not(a & 1<<i and b & 1<<j) for i,j in conflicts)), None)
        assert bool(pair) == (len(conflicts) == 35)
        if pair is not None:
            source = [representatives[i][mask] for i, mask in enumerate(pair)]
            base = {n: source[side][e] in values for n, (side,e,values) in enumerate(local, 1)}
            assert all(any(base[origin[abs(l)]] == (l > 0) for l in c) for c in mixed)
        checked += 1
    # Negative coefficients and many-to-one coordinate maps commute with restriction.
    domain = list(product(range(3), repeat=3))
    weight = {x: rng.randrange(-5, 6) for x in domain}
    tests = 0
    functions = [(frozenset({0}), lambda x: x[0] % 2),
                 (frozenset({0, 1}), lambda x: int(x[0] == x[1])),
                 (frozenset({1, 2}), lambda x: int(x[1] + x[2] >= 2))]
    for u in range(8):
        for v in range(8):
            if u & ~v:
                continue
            indices = [i for i in range(3) if v >> i & 1]
            keep = [i for i in indices if u >> i & 1]
            pushed = defaultdict(int)
            for x, value in weight.items():
                pushed[tuple(functions[i][1](x) for i in indices)] += value
            small = defaultdict(int)
            for y, value in pushed.items():
                small[tuple(y[indices.index(i)] for i in keep)] += value
            support = set().union(*(functions[i][0] for i in keep))
            marginalized = defaultdict(int)
            for x, value in weight.items():
                marginalized[tuple(x[i] if i in support else 0 for i in range(3))] += value
            direct = defaultdict(int)
            for x, value in marginalized.items():
                direct[tuple(functions[i][1](x) for i in keep)] += value
            assert small == direct
            tests += 1
    print(f"{trials} pinned rectangle instances, {checked} cubic instances, "
          f"one missing conflict: {len(origin)} occurrence variables and {len(mixed)} clauses, "
          f"{tests} marginal identities")


if __name__ == '__main__':
    main()
