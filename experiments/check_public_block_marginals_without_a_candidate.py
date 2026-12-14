"""Verify the short marginal certificates without solving a giant LP."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

import numpy as np
from a_unique_cover_after_deterministic_expansion import Unique, pilot
from check_binary_pin_degree_on_a_fixed_prime_thirteen_host import graph
from public_block_marginals_without_a_candidate import (
    components,
    forms,
    local_law,
    old_law,
    parity_fixture,
    triple_support,
    unpack,
)
from visible_clauses_on_two_fixed_demand_matrices import Public


def carrier_test():
    h = Unique(*pilot(32600), {q: [(0, 1)] for q in (3, 5)}, 2, homogeneous=False)
    for i in range(2):
        local = {q: h.local[q][i] for q in (3, 5)}
        ids = np.flatnonzero((local[3].U[0] == 1) & (local[5].U[0] == 1))
        assert len(ids) == 21700
        for w in range(1, 15):
            for q, L in local.items():
                v = (w * L.U[0] + L.U[1]) % q
                assert np.all(v[ids] == w % q)
                assert int(L.read(v)[0]) == w % q
    print("Layouts 2, common readout positions", len(ids), "x 14 old pairs")


def certificates():
    fibers = Counter()
    for r in product(range(15), repeat=3):
        p = unpack(r)
        if max(p) <= 1:
            assert forms(p)[3:6] == r
            fibers[p] += 1
    assert fibers == Counter(product((0, 1), repeat=3))
    cut, _ = triple_support({(0, 0, 0)})
    # Support alone still permits the locally wrong pivot triple.
    assert (0, 0, 0) in cut[0, 1, 2]
    assert len(cut[3, 4, 5]) == 7 and all(sum(unpack(t)) >= 1 for t in cut[3, 4, 5])
    for keep in fibers:
        tables, edges = triple_support(set(fibers) - {keep})
        assert all(len(v) == 1 for v in tables.values())
        assert all(e == {(forms(keep)[i], forms(keep)[j])} for (i, j), e in edges.items())
    # Forbid each pair of signed events with one grounded bit. That
    # difference direction must encode the two signed events exactly.
    for a, b, pad in fibers:
        f = {(a, b, pad)}
        _, e = triple_support(f, {2: pad})
        assert (a, b) not in e[0, 1]
        # Use x-y or x+y according to the signed orientations.
        axis = 4 if a == b else 3
        expected = [p for p in fibers if p not in f and p[2] == pad]
        for j in [0, 1]:
            assert e[j, axis] == {(p[j], forms(p)[axis]) for p in expected}
            assert len({r for x, r in e[j, axis]}) == 3
    print("Orders 3375, valid 8, pad masks 8, conflicts 8, active 7 vs 8 pivot atoms")


def tiny_lp():
    """Exact rational feasibility for every 50-block trial. Quotient the
    proportional directions and remove zeros forced by the base supports.
    A triangle and each of its three projections have matching marginals.
    """
    from subprocess import run

    p = Public(3)
    lines = ["(set-logic QF_LRA)"]

    def emit(x):
        lines.append("(assert " + x + ")")

    def plus(v):
        return "(+ " + " ".join(v) + ")" if v else "0"

    t, _ = triple_support(set())
    masses = {}
    for scope, cells in t.items():
        for cell in sorted(cells):
            z = f"t{len(masses)}"
            lines.append(f"(declare-const {z} Real)")
            emit(f"(>= {z} 0)")
            masses[scope, cell] = z
        emit("(= " + plus([masses[scope, c] for c in sorted(cells)]) + " 1)")
    for i, j in combinations(range(7), 2):
        pieces = []
        for u, values in t.items():
            if i not in u or j not in u:
                continue
            d = {}
            for c in sorted(values):
                d.setdefault((c[u.index(i)], c[u.index(j)]), []).append(masses[u, c])
            pieces.append(d)
        for entry in sorted(pieces[0]):
            emit("(= " + " ".join(plus(d[entry]) for d in pieces) + ")")
    # A single occurrence suffices because every triangle containing that
    # class is connected via triangles sharing a pair at the class.
    single = {}
    for i in range(7):
        u = next(u for u in t if i in u)
        for c in sorted(t[u]):
            single.setdefault((i, c[u.index(i)]), []).append(masses[u, c])
    trial = []
    signs = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    for mask, pin in product(range(256), range(2)):
        rhs = p.trial(mask, 0, pin)
        active, _ = p.decode(rhs)
        lines.append("(push 1)")
        forbidden = {(0, 1 - pin)}
        for c in active:
            bits = tuple(int(x < 0) for x in c)
            s = tuple(1 - 2 * b for b in bits)
            if s not in signs:
                s = tuple(-i for i in s)
            k = 3 + signs.index(s)
            forbidden.add((k, forms(bits)[k]))
        for a in sorted(forbidden):
            emit("(= " + plus(single[a]) + " 0)")
        lines.extend(["(check-sat)", "(pop 1)"])
        succeeds = any(all(p.project(rhs, (pin, *tail))) for tail in product((0, 1), repeat=2))
        trial.append("sat" if succeeds else "unsat")
    out = run(
        ["z3", "-in"], input="\n".join(lines) + "\n", text=True, capture_output=True, check=True
    ).stdout.splitlines()
    assert out == trial
    print("QF_LRA rows", len(t), "cells", len(masses), "trials", Counter(out))


def graph_test():
    p = Public(20)
    rng = Random(1536)
    for j in range(10):
        names = list(range(2, 21))
        if j:
            rng.shuffle(names)
        perm = [0, (-1) ** j] + [i * (rng.choice((-1, 1)) if j else 1) for i in names]

        def send(t, permutation=perm):
            return permutation[abs(t)] * (1 if t > 0 else -1)

        rows = [tuple(map(send, c)) for c in graph()[0]]
        mask = p.mask(rows)
        pos = int(perm[1] < 0)
        good = p.trial(mask, 0, pos)
        x = [int(perm[i] < 0) for i in sorted(range(1, 21), key=lambda i: abs(perm[i]))]
        assert all(p.project(good, x))
        wrong = p.trial(mask, 0, 1 - pos)
        read, pins = p.decode(wrong)
        assert pins == {1: 1 - pos}
        # Compare every recovered signed clause with the actual
        # orientation of the incidence proof, discarding no auxiliaries.
        labels = {abs(t): (1 if t > 0 else -1) * i for i, t in enumerate(perm)}
        clauses = {frozenset(labels[abs(t)] * (1 if t > 0 else -1) for t in c) for c in read}
        assert len(clauses) == 65
        for bits in product(range(2), repeat=3):
            if any(bits):
                assert {t * (-1) ** b for t, b in zip((18, 19, 20), bits)} in clauses
        requests = [tuple(range(i, i + 3)) for i in range(2, 14, 3)]
        for y, (a, b, c) in enumerate(requests, 14):
            assert {-1, a, y} in clauses and {-y, b, c} in clauses
            assert {-y, 1, 18} in clauses
            assert all({-t, 1, 18} in clauses for t in (a, b, c))
        slots = list(zip(*requests))
        for h in slots:
            assert all({-a, -b, 18} in clauses for a, b in combinations(h, 2))
            assert len(h) <= 6
        assert len(requests) > len(slots)
        # One deterministic pair-law candidate on all groups. Every
        # proportional class chooses its own old value. Independent
        # classes pair freely over both fields, as proved in the note.
        v = p.project(wrong, x)
        for k in range(0, len(p.clauses), 8):
            for d in range(4):
                a, b = 13 * p.n + k + d, 13 * p.n + k + 7 - d
                t = next(w for w in range(15) if (v[a] + w) % 15 and (v[b] - w) % 15)
                v[a] = (v[a] + t) % 15
                v[b] = (v[b] - t) % 15
        # Control slot at the wrong query, plus all its unary aliases.
        pivot = p.project(wrong, [1 - pos, *x[1:]])
        v[:13] = pivot[:13]
        v[-p.n] = pivot[-p.n]
        assert all(v)
    print("10 signed public pins, 9400 positions, 65 activations, 4 requests > 3 paired capacities")


def marginal(mu, keep):
    out = Counter()
    for x, a in mu.items():
        out[tuple(x[i] for i in keep)] += a
    return out


def partitions(names, slots):
    """Unordered partitions into ≤slots nonempty parts of size ≤3."""
    if not names:
        yield ()
    elif slots and len(names) <= 3 * slots:
        i = names[0]
        for r in range(min(len(names), 3)):
            for extra in combinations(names[1:], r):
                block = (i, *extra)
                rest = tuple(x for x in names[1:] if x not in extra)
                for p in partitions(rest, slots - 1):
                    yield (block, *p)


@cache
def replacements(ids):
    return tuple(partitions(ids, 2))


def packing():
    # The mask can forbid one candidate triple. Its zero value is then
    # an empty event because the observed output may never be zero.
    p = Public(7)
    aliases = 0
    for pin in range(2):
        for mask in (0, (1 << len(p.clauses)) - 1):
            pts = []
            rhs = p.trial(mask, 0, pin)
            for t in product((0, 1), repeat=6):
                pts.append(((pin, *t), p.project(rhs, (pin, *t))))
            for size in (1, 2, 3):
                for g in combinations(range(2, 8), size):
                    for target in product((0, 1), repeat=size):
                        if size == 1:
                            idx = 13 * (g[0] - 1)
                            value = (target[0] - 2) % 15
                        else:
                            names = (1, *g) if size == 2 else g
                            bits = (pin, *target) if size == 2 else target
                            row = tuple(-i if b else i for i, b in zip(names, bits))
                            idx = 13 * p.n + p.order[row]
                            value = 0 if mask else 10
                        for t, v in pts:
                            assert (v[idx] == value) == (tuple(t[i - 1] for i in g) == target)
                            aliases += 1
    # Every regrouping into at most four cells can use a sequence of
    # replacements touching at most two old and two new cells. Include
    # the sizes that need splitting or merging, not just all full triples.
    sizes = []
    for n in range(1, 13):
        all_parts = set(partitions(tuple(range(n)), 4))
        seed = min(all_parts)
        seen = {seed}
        stack = [seed]
        while stack:
            groups = stack.pop()
            for r in (1, 2):
                for take in combinations(groups, r):
                    other = tuple(g for g in groups if g not in take)
                    members = tuple(sorted(i for g in take for i in g))
                    for sub in replacements(members):
                        cand = tuple(sorted(other + sub))
                        if len(cand) <= 4 and cand not in seen:
                            seen.add(cand)
                            stack.append(cand)
        assert seen == all_parts
        sizes.append(len(seen))
    assert sizes[-1] == 15400
    print("Packing", aliases, "raw aliases and split/merge reach", sizes)


def parity():
    trials = deletions = checks = relocations = 0
    rng = Random(1523)
    for sign in (0, 1):
        g, clauses = parity_fixture(7, sign)
        n = max(max(d.values()) for d in g.values())
        p = Public(n)
        mask = p.mask(clauses)
        assert mask.bit_count() == 4 * len(g)
        for bit in (0, 1):
            rhs = p.trial(mask, 0, bit)
            old = p.project(rhs, [bit] + [0] * (n - 1))
            assert all(old) == (bit == sign)
            # The XOR of all vertex charges must equal the switch.
            assert all(sum(i in d.values() for d in g.values()) == 2 for i in range(2, n + 1))
            active = set(map(tuple, p.decode(rhs)[0]))
            assert active == set(clauses)
            grid = [((i,), -r) for i in range(1, n + 1) for r in range(2, 15)]
            grid += [(c, 0 if c in active else 10) for c in p.clauses]
            grid += [((i,), bit - 1 if i == 1 else -6) for i in range(1, n + 1)]
            cells = sorted(active)
            assert len(grid) == p.d
            for trial in range(150):
                c = cells[trial % len(cells)]
                scope = [(c, 0), *rng.sample(grid, 2)]
                nodes = sorted({abs(i) for w, _ in scope for i in w})
                giant = components(g, set(nodes))[0]
                if len(giant) * 2 <= len(g):
                    continue
                x = local_law(g, nodes, bit, sign, min(giant))
                y = local_law(g, nodes, bit, sign, max(giant))
                assert x == y and sum(x.values()) == 1
                relocations += 1
                full = old_law(g, scope, bit, sign)
                trials += 1
                checks += len(full)
                for keep in combinations(range(3), 2):
                    assert marginal(full, keep) == old_law(g, [scope[i] for i in keep], bit, sign)
                    deletions += 1
    assert trials > 400
    print(
        "Tested giant scopes",
        trials,
        "positive cells",
        checks,
        "exact projections",
        deletions,
        "movements",
        relocations,
    )


if __name__ == "__main__":
    carrier_test()
    certificates()
    tiny_lp()
    graph_test()
    packing()
    parity()
