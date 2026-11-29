"""Recover the old proper signed CNF from the unsigned scopes of a legal side-13 print."""

from array import array
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, isqrt


def scope_buffer(clauses):
    """Store unsigned scopes in one pass, including multiplicities. Compact sparse site names."""
    data = array('Q')
    largest = 0
    for clause in clauses:
        a, b, c = map(abs, clause)
        if not a or not b or not c or a == b or b == c or a == c:
            raise ValueError("expected three distinct nonzero names")
        largest = max(largest, a, b, c)
        if largest.bit_length() > 64 and isinstance(data, array):
            data = list(data)
        data.extend((a, b, c))
    if not data:
        raise ValueError("empty print")
    if largest > len(data):
        labels = {name: j for j, name in enumerate(sorted(set(data)), 1)}
        data = array('Q', (labels[v] for v in data))
        largest = len(labels)
    return data, largest


def block_structure(data, largest, retain_blocks=False):
    """Recover the raw triples, optionally retaining private contact names for word transport."""
    degree = array('Q', [0])*(largest+1)
    for v in data:
        degree[v] += 1
    max_degree = max(degree)
    if max_degree <= 576 or degree.count(max_degree) != 1:
        raise ValueError("no unique native anchor")
    anchor = degree.index(max_degree)
    private = bytearray(0 < d <= 12 for d in degree)
    if any(12 < d < 96 or (d > 576 and v != anchor) for v, d in enumerate(degree)):
        raise ValueError("unexpected shared or private degree")
    parent = array('q', [-1])*(largest+1)

    def root(v):
        while parent[v] >= 0:
            p = parent[v]
            if parent[p] >= 0:
                parent[v] = parent[p]
            v = p
        return v

    def union(a, b):
        a, b = root(a), root(b)
        if a != b:
            if parent[a] > parent[b]:
                a, b = b, a
            parent[a] += parent[b]
            parent[b] = a

    def triples():
        it = iter(data)
        return zip(it, it, it, strict=True)

    for a, b, c in triples():
        inside = [v for v in (a, b, c) if private[v]]
        if not inside:
            raise ValueError("a native row must touch its private block")
        for v in inside[1:]:
            union(inside[0], v)
    contacts = {}
    for a, b, c in triples():
        for v, other, last in ((a,b,c), (b,c,a), (c,a,b)):
            if not private[v] and v != anchor:
                inside = other if private[other] else last
                if not private[inside]:
                    raise ValueError("missing private contact")
                names = contacts.setdefault(root(inside), [])
                if v not in names:
                    names.append(v)
    scopes = set()
    sizes = set()
    for v, names in contacts.items():
        sizes.add(-parent[v])
        if len(names) != 3:
            raise ValueError("a block must have three raw contacts")
        scopes.add(tuple(sorted(names)))
    if sizes not in ({10}, {13}):
        raise ValueError("unknown private block size")
    block_rows = 19 if sizes == {10} else 25
    n = len(data)//3
    if n != block_rows*len(contacts) or len(contacts) != 4*len(scopes):
        raise ValueError("incomplete parity orbit inventory")
    if retain_blocks:
        representatives = array('q', (root(v) if private[v] else -1 for v in range(largest+1)))
        return scopes, n, block_rows, anchor, representatives, contacts
    return scopes, n, block_rows


def recover_parity_scopes(clauses):
    """Remove the common anchor and private junction interiors; return the anonymous raw triples."""
    return block_structure(*scope_buffer(clauses))


def graph_components(adjacency):
    ids = {}
    for v in adjacency:
        if v in ids:
            continue
        label = v
        ids[v] = label
        stack = [v]
        while stack:
            for w in adjacency[stack.pop()]:
                if w not in ids:
                    ids[w] = label
                    stack.append(w)
    return ids


@dataclass
class RecoveredSource:
    clauses: tuple
    gates: int
    parity_rows: int
    printed_rows: int
    rows_per_block: int


@dataclass
class RecoveredGeometry:
    clean_neighbors: dict
    crossing: list
    module_at: dict
    wire_at: dict
    reference: int
    gates: dict
    gate_at: dict
    definitions: dict
    final_clauses: dict


def decode_scopes(scopes, printed_rows, rows_per_block, retain_geometry=False):
    """Infer the wire circuit directly on raw pairs. Source sites carry arbitrary fresh names."""
    adjacency = defaultdict(set)
    for triple in scopes:
        for a, b in combinations(triple, 2):
            adjacency[a].add(b)
            adjacency[b].add(a)
    if any(len(nbrs) > 96 for nbrs in adjacency.values()):
        raise ValueError("raw incidence exceeds the side-thirteen degree bound")
    crossing = []
    for triple in scopes:
        a, b, c = triple
        if len(adjacency[a] & adjacency[b]) == 2:
            if len(adjacency[b] & adjacency[c]) != 2 or len(adjacency[c] & adjacency[a]) != 2:
                raise ValueError("partial crossing")
            crossing.append(triple)
    for triple in crossing:
        for a, b in combinations(triple, 2):
            adjacency[a].discard(b)
            adjacency[b].discard(a)
    wire_at = graph_components(adjacency)
    module_at = {}
    wires = {}
    for u in {v for row in crossing for v in row}:
        if u in module_at:
            continue
        neighbors = adjacency[u]
        contacts = Counter(w for v in neighbors for w in adjacency[v])
        module = {u} | neighbors | {v for v, n in contacts.items() if n >= 3}
        if len(module) != 30 or any(v in module_at for v in module):
            raise ValueError("could not isolate a two-copy gate module")
        name = min(module)
        for v in module:
            module_at[v] = name
        wires[name] = wire_at[u]
    gate_graph = defaultdict(set)
    for triple in crossing:
        mods = tuple(module_at[v] for v in triple)
        for a, b in combinations(mods, 2):
            gate_graph[a].add(b)
            gate_graph[b].add(a)
    gate_names = graph_components(gate_graph)
    gate_blocks = defaultdict(set)
    for module, gid in gate_names.items():
        gate_blocks[gid].add(module)
    counts = Counter(wires.values())
    if not counts:
        raise ValueError("no gate occurrences")
    reference, nref = counts.most_common(1)[0]
    if list(counts.values()).count(nref) != 1:
        raise ValueError("ambiguous common reference")
    definitions, gates = {}, {}
    finals = []
    for gid, modules in gate_blocks.items():
        if len(modules) != 6:
            raise ValueError("a gate must have six modules")
        pairs = set()
        for a in modules:
            opposite = modules - gate_graph[a] - {a}
            if len(opposite) != 1:
                raise ValueError("gate opposite pair is ambiguous")
            b = next(iter(opposite))
            pairs.add(tuple(sorted((a, b))))
        inputs, outputs = [], []
        for a, b in pairs:
            x, y = wires[a], wires[b]
            if x == y:
                outputs.append(x)
            elif reference in (x, y):
                inputs.append(y if x == reference else x)
            else:
                raise ValueError("missing reference on an input leg")
        if len(outputs) != 1 or len(inputs) != 2:
            raise ValueError("invalid gate wiring")
        z, operands = outputs[0], tuple(sorted(inputs))
        if retain_geometry:
            gates[gid] = (*operands, z)
        if z == reference:
            finals.append((gid,operands))
        elif z not in definitions:
            definitions[z] = operands
        else:
            raise ValueError("a derived wire has several definitions")

    def literal(w):
        if w not in definitions:
            return -w
        u, v = definitions[w]
        if u != v or u in definitions:
            raise ValueError("expected an inverted original source site")
        return u

    clauses, final_clauses = [], {}
    for gid,pair in finals:
        products = [w for w in pair if w in definitions and definitions[w][0] != definitions[w][1]]
        if len(products) != 1:
            raise ValueError("missing unique first product at a final gate")
        p = products[0]
        other = pair[1] if pair[0] == p else pair[0]
        clause = tuple(sorted((literal(definitions[p][0]), literal(definitions[p][1]), literal(other))))
        if len({abs(v) for v in clause}) != 3:
            raise ValueError("decoded old clause is not proper")
        clauses.append(clause)
        if retain_geometry:
            final_clauses[gid] = clause
    if not clauses:
        raise ValueError("no old clause outputs")
    source = RecoveredSource(tuple(sorted(clauses)), len(gate_blocks), len(scopes), printed_rows, rows_per_block)
    if retain_geometry:
        return source, RecoveredGeometry(adjacency, crossing, module_at, wire_at, reference,
                                          gates, gate_names, definitions, final_clauses)
    return source


def decode_native(clauses):
    return decode_scopes(*recover_parity_scopes(clauses))


def opposite_low_ports(clauses):
    """Solve for opposite truth values at the two lower-degree ports of every cover row."""
    degree = Counter(abs(x) for clause in clauses for x in clause)
    adjacency = defaultdict(list)
    for clause in clauses:
        a, b, c = sorted(clause, key=lambda x: degree[abs(x)])
        if degree[abs(b)] >= degree[abs(c)]:
            raise ValueError("the row does not have two identifiable low-degree ports")
        parity = 1 ^ (a < 0) ^ (b < 0)
        adjacency[abs(a)].append((abs(b), parity))
        adjacency[abs(b)].append((abs(a), parity))
    values = {}
    for a in adjacency:
        if a in values:
            continue
        values[a] = 0
        stack = [a]
        while stack:
            v = stack.pop()
            for w, parity in adjacency[v]:
                bit = values[v] ^ parity
                if w in values:
                    if values[w] != bit:
                        return None
                else:
                    values[w] = bit
                    stack.append(w)
    return {v: values.get(v, 0) for v in degree}


def energy_interval(source, lo, hi):
    m = len(source.clauses)
    base = 4*source.gates
    lower = Fraction(base+2*lo, source.printed_rows)
    upper = (Fraction(base+2*hi, source.printed_rows)
             + 2*(m+Fraction(4*hi, 3))/(497*source.printed_rows)
             + Fraction(1, 4*source.rows_per_block*2**123) + Fraction(8192, 2**256))
    return lower, upper


def binary_loss_bounds(rows):
    """Bound the optimum on one bipartite component of active signed two-literal rows."""
    if not rows:
        return 0, 0
    left = sorted({abs(x) for x, _ in rows})
    right = sorted({abs(y) for _, y in rows})
    rid = {v: i for i, v in enumerate(right)}
    lid = {v: i for i, v in enumerate(left)}
    a, b = len(left), len(right)
    matrix = [[0]*b for _ in left]
    unary = [0]*a
    rhs = [0]*b
    for x, y in rows:
        i, j = lid[abs(x)], rid[abs(y)]
        sx, sy = 1-2*(x<0), 1-2*(y<0)
        unary[i] += sx
        rhs[j] += sy
        matrix[i][j] += sx*sy
    gram = [[0]*a for _ in left]
    for i, row in enumerate(matrix):
        for j in range(i+1):
            gram[i][j] = gram[j][i] = sum(x*y for x,y in zip(row, matrix[j]))
    sums = [sum(map(abs, row)) for row in gram]
    corr = isqrt(a*b*max(sums))
    # Price either unit change at the only two sites bearing nonzero linear coefficients.
    # This remains a sound optimization at an arbitrary input.
    us = [i for i, x in enumerate(unary) if x]
    vs = [i for i, x in enumerate(rhs) if x]
    if len(us) == len(vs) == 1:
        i, k = us[0], vs[0]
        for step in (1,-1):
            adjusted = [gram[i][j]+step*matrix[j][k] for j in range(a)]
            adjusted[i] += step*matrix[i][k]+1
            norm = max([sum(map(abs, adjusted))] + [
                sums[j] + abs(adjusted[j])-abs(gram[i][j]) for j in range(a) if j != i])
            corr = min(corr, 1+isqrt(a*b*norm))
    lower4 = len(rows)-sum(map(abs,unary))-sum(map(abs,rhs))-corr
    gain = 0
    for column, offset in zip(zip(*matrix), rhs):
        weights = Counter(abs(x) for x in column if x)
        gain += expected_absolute(tuple(sorted(weights.items())), offset)
    return max(0, (lower4+3)//4), (len(rows)-gain)//4


@cache
def expected_absolute(coefficients, offset):
    """Exact E|offset + signed sum|, with fair independent signs and grouped absolute weights."""
    law = {offset: 1}
    for weight, n in coefficients:
        nxt = Counter()
        for j in range(n+1):
            delta, mult = weight*(2*j-n), comb(n,j)
            for total, count in law.items():
                nxt[total+delta] += count*mult
        law = nxt
    return Fraction(sum(abs(k)*v for k,v in law.items()), sum(law.values()))


def pinned_bipartite_bounds(clauses, pins):
    """An input-verifiable old-loss interval, including repeated pairs and arbitrary signs."""
    pins = tuple(pins)
    pin_id = {v: i for i, v in enumerate(pins)}
    rows, adj = [], defaultdict(set)
    for c in clauses:
        fixed = [x for x in c if abs(x) in pin_id]
        if len(fixed) != 1:
            raise ValueError("each old clause must contain exactly one selected pin")
        z = fixed[0]
        x, y = (v for v in c if v != z)
        adj[abs(x)].add(abs(y))
        adj[abs(y)].add(abs(x))
        rows.append((pin_id[abs(z)], z<0, x, y))
    side, component = {}, {}
    for v in adj:
        if v in side:
            continue
        side[v] = 0
        component[v] = v
        stack = [v]
        while stack:
            w = stack.pop()
            for u in adj[w]:
                if u not in side:
                    side[u] = 1-side[w]
                    component[u] = v
                    stack.append(u)
                elif side[u] == side[w]:
                    raise ValueError("the free pair graph must be bipartite")
    low = high = len(clauses)
    for word in range(1 << len(pins)):
        parts = defaultdict(list)
        for j, neg, x, y in rows:
            if ((word >> j) & 1) == neg:
                key = component[abs(x)]
                parts[key].append((y, x) if side[abs(x)] else (x, y))
        bounds = [binary_loss_bounds(part) for part in parts.values()]
        low = min(low, sum(l for l,_ in bounds))
        high = min(high, sum(u for _,u in bounds))
    return low, high


def cover_energy_interval(source):
    """Certify an interval from the clauses themselves, using at most four high-degree pins."""
    degree = Counter(abs(x) for c in source.clauses for x in c)
    high_degree = max(degree.values())
    pins = [v for v,d in degree.items() if d == high_degree]
    if len(pins) > 4:
        raise ValueError("the bounded-pin certificate uses at most four maximum-degree sites")
    witness = opposite_low_ports(source.clauses)
    if witness is None:
        lo, hi = pinned_bipartite_bounds(source.clauses, pins)
    else:
        assert all(any(witness[abs(v)] ^ (v < 0) for v in c) for c in source.clauses)
        lo = hi = 0
    lower, upper = energy_interval(source,lo,hi)
    return lower, upper, witness
