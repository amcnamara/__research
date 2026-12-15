"""Exact arbitrary raw-bit requests, given a completion of the marked matrix sites.

Mark only the bit displayed in the affected test and the active bits of its
clause. A completion preserving these bits has the same feasibility under
the requests. Handle the majority sites and the nonunique horizontal paths.
"""

from collections import defaultdict
from itertools import product

from finding_a_cover_by_one_ternary_equation_per_square import STATES
from programming_a_single_ternary_strip_by_matching_requests import prescribe, values
from releasing_one_vertex_of_a_programmed_matching import valid
from retaining_a_matching_of_requested_ternary_colours import pairs, step


def lists(P, items):
    """Find possible tail colours and the corresponding three-core lifts."""
    owners = {}
    names = {}
    cores = P.M.source.cores
    for e, occ in enumerate(P.options):
        for j in occ:
            for v in cores[j].sites:
                owners[v] = e
    touched = {owners[v] for v in items}
    local = defaultdict(list)
    for r in P.C:
        e = owners[abs(r[0])]
        if e in touched and all(owners[abs(v)] == e for v in r):
            local[e].append(r)
    allowed = {e: set() for e in touched}
    for e in sorted(touched):
        occ = P.options[e]
        variables = [v for j in occ for v in cores[j].sites]
        assert len(set(variables)) == 9 and len(local[e]) == 13
        for trit, j in enumerate(occ):
            for w in product(range(2), repeat=9):
                if any(items.get(v, b) != b for v, b in zip(variables, w, strict=True)):
                    continue
                for p, group in enumerate(occ):
                    r, s = P.M.local[group]
                    hit = bool(w[3 * p + r.bit_length() - 1]) != bool(s & r)
                    if hit != (group == j):
                        break
                else:
                    cand = dict(zip(variables, w, strict=True))
                    if valid(cand, local[e]):
                        names[j] = cand
                        allowed[e].add(trit)
                        break
    return allowed, names


def footprint(P, allowed):
    k, U, V, _, _, _ = P.shape
    n = len(U)
    slot = {w: i for i, v in enumerate(V) for w in (v, (v + k) % n)}
    protected = set()
    for e in allowed:
        v = e // 2 if e < 2 * n else (e - 2 * n) // 4
        i, m = divmod(slot[v], 3 * k)
        z, pos = divmod(m, k)
        if z == 1:
            protected.update(P.rows[i])
        j, r = divmod(pos - 5, 18)
        if 0 <= j < P.B and (
            z == 1 or (z == 0 and 8 <= r <= 11) or (z == 2 and 6 <= r <= 9)
        ):
            protected.add(j)
    return sorted(protected)


def close_filtered(P, bits, L):
    if not valid(dict(enumerate(bits, 1)), P.cnf):
        return
    k, U, V, Q, d, gates = P.shape
    W = prescribe(gates, Q, P.signs, P.rows) | values(gates, bits)
    n = len(U)

    def ok(i, u, p, X, b):
        if U[i][1] in L and X not in L[U[i][1]]:
            return False
        if U[i][0] in L and (b + 2) % 3 not in L[U[i][0]]:
            return False
        for j, c in enumerate(STATES[u % 3, (1 + p) % 3, X, (b + 2) % 3]):
            e = 2 * n + 4 * i + j
            if e in L and c not in L[e]:
                return False
        return True

    live = {(a, a) for a in pairs}
    parents = []
    for v in V:
        top = (v + k) % n
        u, t, a = d[U[v - k - 1][1]], d[U[v - 1][1]], d[U[v][0]]
        e = U[v - k][0]
        p, q = (W[e] + d[e]) % 3, W[U[top][0]]
        table = step(u, t, a, p, q)
        back = {}
        for s, r in sorted(live):
            for z, b in table[r]:
                if ok(v, r[0] + u, p, z[0], b) and ok(top, r[1] + t, b + a, z[1], q):
                    back.setdefault((s, z), (r, b))
        parents.append(back)
        if not back:
            return
        live = back
    s = next((s for s in pairs if (s, s) in live), None)
    if s is None:
        return
    z = s
    for v, t in zip(reversed(V), reversed(parents), strict=True):
        W[U[v][1]], W[U[(v + k) % n][1]] = z
        z, W[U[v][0]] = t[s, z]
    assert z == s
    return W


class Restrictions:
    def __init__(self, raw, fixed):
        assert set(fixed) <= raw.names.keys() | raw.unused
        self.raw, self.fixed = raw, fixed
        interior = {raw.names[j]: b for j, b in fixed.items() if j in raw.names}
        self.allowed, self.patch = lists(raw.program, interior)
        self.touched = footprint(raw.program, self.allowed)

    def lift(self, bits):
        P = self.raw.program
        W = close_filtered(P, bits, self.allowed)
        if not W:
            return
        A = P.pack(W, self.patch)
        X = self.raw.restore(A)
        X.update({v: b for v, b in self.fixed.items() if v in self.raw.unused})
        assert self.fixed.items() <= X.items() and valid(X, self.raw.D)
        return X

    def answer(self, complete):
        """complete supplies one compatible full matrix vector or a proof of absence.

        Consistency across markings is respected by querying complete afresh for
        each assignment to their union. None is an outside result.
        """
        declined = False
        for z in product(range(2), repeat=len(self.touched)):
            pins = dict(zip(self.touched, z, strict=True))
            bits = complete(pins)
            if bits is None:
                declined = True
            elif bits is not False:
                assert all(bits[i] == v for i, v in pins.items())
                W = self.lift(bits)
                if W:
                    return W
        return None if declined else False
