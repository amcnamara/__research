"""Compile two one-sided tests in the original signed gate budget.

Rows are old names in topological order. Even/odd names retain their
actual AND/OR polarity. Rewiring can keep dead gates below a live parent.
A boundary is a set of uses, not a deletion of shared signals.
"""

from collections import Counter
from itertools import combinations, product
from math import comb

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from sharing_boolean_elimination_under_the_affine_permission_guard import (
    Gates,
    check_layout,
    compile_packet_solver,
    leaf,
    literal_oracle,
    pattern,
)


class Graph:
    def __init__(self, d, output, replacements=None, cleanup=None, extra=()):
        self.d = d
        self.out = output
        full = d.cone(output) if cleanup is None else cleanup
        self.rows = {g: d.args(g) for g in full if g >= d.offset}
        self.rows.update(extra)
        self.wires = replacements or {}
        self.reduce()

    def reduce(self):
        reached = {self.out}
        for g in sorted(self.rows, reverse=True):
            if g in reached:
                reached.update(self.rows[g])
        self.labels = sorted(reached)
        self.rows = {g: self.rows[g] for g in self.labels if g in self.rows}
        self.src = [g for g in self.labels if g not in self.rows]
        self.fan = Counter(v for pair in self.rows.values() for v in pair)
        self.height = {g: 0 for g in self.src}
        for g, (a, b) in self.rows.items():
            self.height[g] = max(self.height[a], self.height[b]) + 1
        self.depth = self.height[self.out]
        self.joins = sum(g & 1 for g in self.rows)
        self.meets = len(self.rows) - self.joins
        self.summary = (self.meets, self.joins, self.depth)

    def eval(self, sources):
        V = {g: sources[g] for g in self.src}
        for g, (a, b) in self.rows.items():
            V[g] = (V[a] | V[b]) if g & 1 else V[a] & V[b]
        return V

    def rewire(self, bypass, selected, parents=None):
        rep = {g: g for g in self.src}
        for g in self.rows:
            rep[g] = rep[bypass[g]] if g in bypass else g
        pairs = {
            g: (rep[a], rep[b]) for g, (a, b) in self.rows.items() if g not in bypass
        }
        nxt = max(self.labels) + 2
        nxt |= 1

        def union(a, b):
            nonlocal nxt
            pairs[nxt] = (a, b)
            nxt += 2
            return nxt - 2

        if parents is None:
            stage = [rep[g] for g in sorted(selected)]
            while len(stage) > 1:
                stage = [
                    union(stage[i], stage[i + 1]) if i + 1 < len(stage) else stage[i]
                    for i in range(0, len(stage), 2)
                ]
            answer = stage[0]
        else:
            # The parent pointers are a rooted tree among the original
            # live names and terminate on the boundary. Compress its unary runs.
            terms = {g: rep[g] for g in selected}
            for g in self.labels:
                if g == self.out or g not in terms:
                    continue
                p = parents[g]
                terms[p] = union(terms[p], terms[g]) if p in terms else terms[g]
            answer = terms[self.out]
        return Graph(self.d, answer, rep, [], pairs)


def first_children(A, alive):
    if not alive[A.out]:
        return A, set(), {}
    present = {A.out}
    crossing = {}
    parents = {}
    edge = set()
    for g in reversed(A.rows):
        if g not in present:
            continue
        a, b = A.rows[g]
        for i, j in [(a, b), (b, a)]:
            parents.setdefault(i, g)
            if alive[i]:
                present.add(i)
            else:
                assert g & 1 and alive[j]
                edge.add(i)
                crossing[g] = j
    if not edge:
        return None, set(), {}
    B = A.rewire(crossing, edge, parents)
    assert B.meets <= A.meets and B.joins <= A.joins - len(crossing) + len(edge) - 1
    assert B.depth <= A.depth
    return B, edge, crossing


def first_ands(A, alive, follow_all=False):
    bypass = {}
    first = set()
    selected = {g for g in A.labels if alive[g]} | {A.out}
    seen = Counter()
    z1 = paid = 0
    for g in reversed(A.rows):
        if g not in selected:
            continue
        a, b = A.rows[g]
        dead = [j for j in [a, b] if not alive[j]]
        if alive[g]:
            if dead:
                assert g & 1 and len(dead) == 1
                bypass[g] = b if a == dead[0] else a
                paid += 1
        elif not dead:
            assert not g & 1
            first.add(g)
        elif g & 1:
            assert len(dead) == 2
            paid += 1
        elif follow_all:
            z1 += len(dead) == 1
            paid += 1
        else:
            dead = dead[:1]
        seen.update(dead)
        selected.update(dead)
    root = int(not alive[A.out])
    held = {g for g in A.rows if not alive[g] and g in selected}
    slack = sum(seen[g] + int(g == A.out) - 1 for g in held)
    empty = sum(seen[g] for g in A.src)
    assert all(seen[g] + int(A.out == g) >= 1 for g in held)
    assert len(first) + slack + empty + z1 == paid + root
    if not first:
        return None, first
    B = A.rewire(bypass, first)
    assert len(B.rows) + slack + empty + z1 + 1 - root <= len(A.rows)
    assert not any(
        not alive[a] or not alive[b] for g, (a, b) in B.rows.items() if g in A.rows
    )
    if not follow_all:
        assert B.meets <= A.meets and B.joins + 1 - root <= A.joins
    return B, first


def joint(A, alive):
    F, edge, bypass = first_children(A, alive)
    assert alive[A.out] and F is not None and edge
    rep = F.wires
    inner = {g: (rep[a], rep[b]) for g, (a, b) in A.rows.items() if g not in bypass}
    Q = Graph(A.d, rep[A.out], {}, [], inner)
    assert Q.depth <= A.depth and all(alive[g] for g in Q.labels)
    assert all(F.rows[g] == Q.rows[g] for g in F.rows.keys() & Q.rows.keys())
    gates = F.rows.keys() | Q.rows.keys()
    j = sum(g & 1 for g in gates)
    k = len(gates) - j
    assert k <= A.meets and j <= A.joins - len(bypass) + len(edge) - 1
    return F, Q, (k, j, max(Q.depth, F.depth)), len(F.rows.keys() & Q.rows.keys())


def pruning(A, alive, V, zero):
    Z = {g: (V[g] if alive[g] else zero) for g in A.src}
    for i, (a, b) in A.rows.items():
        Z[i] = ((Z[a] | Z[b]) if i & 1 else (Z[a] & Z[b])) if alive[i] else zero
    return Z[A.out]


def solvers(A, alive):
    upper, j, bypass = first_children(A, alive)
    lower, p = first_ands(A, alive)
    all_lower, r = first_ands(A, alive, True)
    return [upper, lower, all_lower], (len(j), len(bypass), len(p), len(r))


def trim(G, alive, U, X, values):
    Z, T = first_ands(G, alive)
    V = Z.eval(values)
    items = sorted(g for g in T if V[g] & X)
    assert all(not V[g] & U & ~X for g in T)

    def covers(I):
        acc = 0
        for g in I:
            acc |= V[g]
        return acc & U == X

    for k in range(1, len(items) + 1):
        pool = [I for I in combinations(items, k) if covers(I)]
        if pool:
            # Every retained AND uses a live gate or source as input.
            # Restrict the final OR only. Share the rest of the cone.
            counts = Counter()
            for I in pool:
                F = Z.rewire({}, I)
                assert F.eval(values)[F.out] & U == X
                counts[F.summary] += 1
            print(
                "trim",
                len(T),
                len(items),
                k,
                len(pool),
                sorted(counts.items())[:4],
                pool[0],
            )
            return
    raise AssertionError("no union")


def packed():
    names, layout, _, inputs, tags = check_layout()
    U = (1 << 1024) - 1
    X = pattern(leaf(j) for j in range(1024))
    Y = U ^ X
    assert literal_oracle(names, layout, inputs) == 0xCCCC
    for restore in [False, True]:
        d, _, [(choice, _)] = compile_packet_solver(names, layout, [0], restore=restore)
        bit = d.xor(d.var(tags[0]), d.var(tags[1]))
        wrap = d.meet(d.join(choice, bit), d.join(choice, bit ^ 1))
        # The obfuscated error is the entire negative side on this
        # promise. Ensure the two names are not syntactic duals.
        bad = d.join(wrap, choice ^ 1)
        assert bad != 1
        V = d.evaluate(inputs, (1 << 1040) - 1)
        live = [bool(e & Y) for e in V]
        for g in [choice, wrap, bad]:
            A = Graph(d, g)
            assert V[g] & U == (U if g == bad else X)
            assert all(live[i] or not V[i] & X for i in A.src)
            assert all(w == V[i] for i, w in A.eval(V).items())
            test, cost = solvers(A, live)
            if g == choice:
                trim(A, live, U, X, V)
            if g == bad:
                F, Q, counts, shared = joint(A, live)
                q = Q.eval(V)[Q.out]
                assert (q | F.eval(V)[F.out]) == V[g]
                assert q == pruning(A, live, V, 0) and q & U == Y
                print("joint", counts, shared, Q.summary, format(q >> 1024, "04x"))
            edits = []
            for C in test:
                assert C is not None
                out = C.eval(V)
                assert out[C.out] & U == X
                assert set(C.src) <= set(A.src)
                edits.append(format(out[C.out] >> 1024, "04x"))
            print(
                "elimination",
                restore,
                g == wrap,
                g == bad,
                A.summary,
                cost,
                [C.summary for C in test],
                edits,
            )


def implies(u, v):
    t = z3.Solver()
    t.add(u, z3.Not(v))
    return t.check() == z3.unsat


def real():
    v = 4
    n = 8 * comb(v, 3)
    d = Gates(n)
    A = [z3.Bool(f"p{i}") for i in range(n)]
    # A positive certificate is a fixed assignment. It asks for one
    # permission from each of the four triples.
    words = []
    for b in product([False, True], repeat=v):
        words.append(
            [
                j
                for j in range(n)
                if not any(b[abs(x) - 1] == (x > 0) for x in decode_corner(v, j))
            ]
        )
    assert all(len(row) == 4 and len({i // 8 for i in row}) == 4 for row in words)
    yes = z3.Or([z3.And([A[j] for j in row]) for row in words])
    neg = z3.Not(yes)
    answers = [d.all(d.var(j) for j in row) for row in words]
    g = answers[0]
    # Select a different raw bit from the same triple as the first
    # row bit. The two bits can differ at an accepted input.
    other = next(row for row in words if row[0] != words[0][0])
    last = words.index(other)
    z = d.var(other[0])
    h = d.join(g, z)
    j = d.meet(h, d.all(d.var(i) for i in other[1:]))
    one_no = d.all(d.var(i) ^ 1 for i in range(8, 16))
    fault = d.meet(h, one_no)
    all_hits = d.any([j, *[a for k, a in enumerate(answers) if k != last]])
    wrong = d.any([fault, j, *[a for k, a in enumerate(answers) if k != last]])
    weak = d.join(wrong, d.var(20))
    src = [z3.BoolVal(False), z3.BoolVal(True)]
    for t in A:
        src.extend([t, z3.Not(t)])
    for key, root in [("exact", all_hits), ("wrong", wrong), ("some", weak)]:
        G = Graph(d, root)
        V = G.eval(src)
        exists = {i: not implies(v, yes) for i, v in V.items()}
        assert implies(yes, V[root])
        assert exists[root] == (key != "exact")
        supported = pruning(G, exists, V, z3.BoolVal(False))
        uncovered = z3.And(yes, z3.Not(supported))
        assert not implies(yes, supported) and implies(neg, supported == V[root])
        if key != "exact":
            F, Q, counts, shared = joint(G, exists)
            q = Q.eval(src)[Q.out]
            assert implies(z3.BoolVal(True), q == supported)
            assert implies(z3.BoolVal(True), V[root] == z3.Or(q, F.eval(src)[F.out]))
            print("joint", counts, shared, Q.summary)
        assert implies(yes, uncovered) == (key != "some")
        tests, cost = solvers(G, exists)
        for C in tests:
            assert C is not None
            w = C.eval(src)[C.out]
            assert implies(uncovered, w) and implies(w, yes)
            if key != "some":
                assert implies(yes, w)
        if key == "wrong":
            C, boundary, bypass = first_children(G, exists)
            assert {g, j} <= boundary and bypass[h] == z
            T = C.eval(src)
            assert j in T and not implies(V[j], T[j])
            assert implies(V[j], z3.Or(T[j], T[g]))
        print("32 signed", key, G.summary, cost, [C.summary for C in tests])


if __name__ == "__main__":
    real()
    packed()
