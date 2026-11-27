"""Check conditional implication projection and affine recovery on proper linear 3CNFs."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product


def restrict(clauses, pins):
    return [
        tuple(s for s in clause if abs(s) not in pins)
        for clause in clauses
        if not any(abs(s) in pins and pins[abs(s)] == (s > 0) for s in clause)
    ]


def implication_analysis(clauses):
    """Return a satisfying assignment or a pair of opposite directed paths."""
    if () in clauses:
        return None, ((), ())
    edges = defaultdict(set)
    for clause in clauses:
        assert 1 <= len(clause) <= 2
        a, b = clause[0], clause[-1]
        edges[-a].add(b)
        edges[-b].add(a)
    sites = sorted({abs(s) for clause in clauses for s in clause})

    def closure(seed):
        parents = {seed: None}
        queue = deque([seed])
        while queue:
            src = queue.popleft()
            for dst in edges[src]:
                if dst not in parents:
                    parents[dst] = src
                    queue.append(dst)
        return parents

    def path(parents, end):
        result = [end]
        while parents[result[-1]] is not None:
            result.append(parents[result[-1]])
        result.reverse()
        return tuple(result)

    chosen = set()
    for i in sites:
        pos, neg = closure(i), closure(-i)
        if -i in pos and i in neg:
            return None, (path(pos, -i), path(neg, i))
        if i in chosen or -i in chosen:
            continue
        for reach in (pos, neg):
            if all(-s not in reach and -s not in chosen for s in reach):
                chosen.update(reach)
                break
        else:
            raise AssertionError("a consistent implication-closed prefix has an extension")
    word = {i: i in chosen for i in sites}
    assert not restrict(clauses, word)
    return word, None


def verify_paths(clauses, paths):
    if paths == ((), ()):
        assert () in clauses
        return
    edge_set = set()
    for row in clauses:
        a, b = row[0], row[-1]
        edge_set.update(((-a, b), (-b, a)))
    fwd, rev = paths
    assert fwd[0] == rev[-1] == -fwd[-1] == -rev[0]
    assert all(pair in edge_set for path in paths for pair in zip(path, path[1:]))


def gadget(ports, first, r):
    """One public clause over ports, realized using 4r private variables."""
    cycle = list(range(first, first + 4 * r))
    rows = [(ports[i % 2], -v, cycle[(i + 1) % len(cycle)]) for i, v in enumerate(cycle)]
    rows += [(ports[2], cycle[0], cycle[2 * r]), (ports[2], -cycle[r], -cycle[3 * r])]
    return rows


def is_linear(rows):
    seen = set()
    for row in rows:
        scope = sorted(map(abs, row))
        assert len(row) == len(set(scope)) == 3
        for pair in combinations(scope, 2):
            if pair in seen:
                return False
            seen.add(pair)
    return True


def emit_parities(scopes, rhs, r):
    rows = []
    first = max(max(scope) for scope in scopes) + 1
    for scope, charge in zip(scopes, rhs):
        for values in product(range(2), repeat=3):
            if sum(values) % 2 == charge:
                continue
            ports = tuple(-i if bit else i for i, bit in zip(scope, values))
            rows.extend(gadget(ports, first, r))
            first += 4 * r
    return rows


def equations_for(scope, allowed):
    if not allowed:
        return [(0, 1)]
    atoms = {sum(p << j for j, p in enumerate(word)) for word in allowed}
    anchor = min(atoms)
    diffs = {x ^ anchor for x in atoms}
    assert all(x ^ y in diffs for x in diffs for y in diffs), "nonaffine projected table"
    equations = []
    for mask in range(1, 1 << len(scope)):
        if all((mask & v).bit_count() % 2 == 0 for v in diffs):
            cols = sum(1 << i for j, i in enumerate(scope) if mask >> j & 1)
            equations.append((cols, (mask & anchor).bit_count() % 2))
    return equations


def solve_gf2(equations):
    pivots = {}
    for row, bit in equations:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = (row, bit)
                break
            other, parity = pivots[i]
            row, bit = row ^ other, bit ^ parity
        if not row and bit:
            return None
    word = 0
    for i, (row, bit) in sorted(pivots.items()):
        if ((row & word).bit_count() % 2) != bit:
            word |= 1 << i
    return word


def recover(rows):
    degrees = Counter(abs(s) for row in rows for s in row)
    public = {v for v, d in degrees.items() if d >= 4}
    adjacency = defaultdict(set)
    row_ids = defaultdict(list)
    for i, row in enumerate(rows):
        private = [abs(s) for s in row if abs(s) not in public]
        assert len(private) == 2
        a, b = private
        adjacency[a].add(b)
        adjacency[b].add(a)
        row_ids[a].append(i)
    unseen = set(adjacency)
    components, projected = [], {}
    while unseen:
        v = unseen.pop()
        group = [v]
        for v in group:
            for w in adjacency[v] & unseen:
                unseen.remove(w)
                group.append(w)
        part = [rows[i] for v in group for i in row_ids[v]]
        scope = tuple(sorted({abs(s) for row in part for s in row} & public))
        allowed = set()
        for bits in product(range(2), repeat=len(scope)):
            residual = restrict(part, dict(zip(scope, bits)))
            solution, cert = implication_analysis(residual)
            if solution is None:
                verify_paths(residual, cert)
            else:
                allowed.add(bits)
        projected[scope] = projected.get(scope, allowed) & allowed
        components.append(part)
    equations = [eq for scope, allowed in projected.items() for eq in equations_for(scope, allowed)]
    word = solve_gf2(equations)
    if word is None:
        return None
    pins = {i: bool(word & (1 << i)) for i in public}
    result = dict(pins)
    for part in components:
        private, _ = implication_analysis(restrict(part, pins))
        result.update(private)
    result = {v: result.get(v, False) for v in degrees}
    assert not restrict(rows, result)
    return result


def guarded_control():
    n = 33
    arrows = ((1, 2, 1, 0), (2, 4, 1, 0), (4, 1, 1, 1),
              (1, 8, 0, 0), (8, 16, 1, 0), (16, 1, 1, 0))
    rows = []
    for i in range(n):
        for a, b, v, w in arrows:
            j, k = 1 + (i + a) % n, 1 + (i + b) % n
            rows.append((-(1 + i), -j if v else j, -k if w else k))
    for i in range(1, n + 1):
        for bit in (0, 1):
            binary = [c for c in restrict(rows, {i: bit}) if len(c) <= 2]
            witness, cert = implication_analysis(binary)
            assert (witness is None) == bool(bit)
            if cert:
                verify_paths(binary, cert)
    assert not restrict(rows, dict.fromkeys(range(1, 34), 0))


def deletion_controls():
    deleted = 0
    for r in (1, 2, 3, 9):
        rows = gadget((1, 2, 3), 4, r)
        assert is_linear(rows)
        for bits in product(range(2), repeat=3):
            residual = restrict(rows, dict(zip((1, 2, 3), bits)))
            word, cert = implication_analysis(residual)
            assert (word is None) == (not any(bits))
            if cert:
                verify_paths(residual, cert)
                for k in range(len(residual)):
                    word, _ = implication_analysis(residual[:k] + residual[k + 1:])
                    assert word is not None
                    deleted += 1
    return deleted


def main():
    guarded_control()
    deleted = deletion_controls()
    scopes = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
    for rhs in product(range(2), repeat=4):
        rows = emit_parities(scopes, rhs, 1)
        assert is_linear(rows)
        assert (recover(rows) is not None) == (sum(rhs) % 2 == 0)
    n = 8
    cyclic = [tuple(1 + (i + j) % n for j in (0, 1, 3)) for i in range(n)]
    rhs = [1, 1, 0, 0, 1, 0, 1, 0]
    rows = emit_parities(cyclic, rhs, 2)
    assert is_linear(rows)
    word = recover(rows)
    raw = tuple(int(word[v]) for v in range(1, n + 1))
    matches = [w for w in product(range(2), repeat=n)
               if [sum(w[i - 1] for i in s) % 2 for s in cyclic] == rhs]
    assert matches == [raw]
    for i in {abs(s) for row in rows for s in row}:
        for bit in (0, 1):
            binary = [c for c in restrict(rows, {i: bit}) if len(c) <= 2]
            sites = [abs(v) for c in binary for v in c]
            assert len(sites) == len(set(sites))
    print(f"33 forced guarded sites; {deleted} one-clause deletions; 16 K4 charges; "
          f"{len(rows)}-clause linear cyclic parity, unique public word {raw}")


if __name__ == "__main__":
    main()
