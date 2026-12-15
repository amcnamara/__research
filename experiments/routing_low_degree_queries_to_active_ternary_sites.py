"""Test polynomial observations on a nonzero release by forward spaces.

The independent labels in this parametrization are arbitrary residues.
A correction at each unreleased vertex uses one path, irrespective of the
requested flow. No degree bound is imposed on the integer carries.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod

from releasing_one_vertex_of_a_programmed_matching import signed, valid


def routes(M, G, x, capacity):
    """A residual-path construction, followed by integral decomposition."""
    starts = sorted(v for v in G if not x[v])
    load = Counter()

    def path(v, permit):
        seen = {v: None}
        tree = [v]
        for w in tree:
            if x[w]:
                p = []
                while w != v:
                    w, e, d = seen[w]
                    p.append((e, d))
                return p[::-1]
            for e, d in M.ports[w]:
                u = M.edges[e][d == 1]
                if u in G and u not in seen and permit(e, d):
                    tree.append(u)
                    seen[u] = (w, e, d)
        return None

    for start in starts:
        p = path(start, lambda e, d: d * load[e] < capacity)
        if p is None:
            return
        for e, d in p:
            load[e] += d
    out = {}
    for start in starts:
        p = path(start, lambda e, d: d * load[e] > 0)
        assert p is not None
        out[start] = p
        for e, d in p:
            load[e] -= d
    return out


class Missing(Exception):
    """One more input of a local function is needed."""


class ImpossibleTrace(Exception):
    """A formal input tuple cannot describe a legal word."""


def product_test(tests, field=3):
    """Polynomial for the indicator that every requested value is attained.

    Each input polynomial should vanish. Monomials are tuples of Boolean
    names, and coefficients are read modulo two or three.
    """

    assert field in (2, 3)

    def mul(A, B):
        p = Counter()
        for a, x in A.items():
            for b, y in B.items():
                p[tuple(sorted(set(a + b)))] += x * y
        return {a: x % field for a, x in p.items() if x % field}

    P = {(): 1}
    for f in tests:
        q = Counter({(): 1})
        q.subtract(mul(f, f) if field == 3 else f)
        P = mul(P, q)
    return P


def terms(query, equations, tape, field=3):
    """Partition each monomial by its finitely many actual input transcripts."""
    result = Counter()
    for names, c in equations.items():
        stack = [{}]
        while stack:
            token = stack.pop()

            def ask(i, token=token):
                if i not in token:
                    raise Missing(i)
                return token[i]

            try:
                value = query(ask)
                good = prod(value(i) for i in names)
            except ImpossibleTrace:
                # No parameter completing this transcript is accepted by
                # the carrier constraints. Do not try to index an empty list.
                continue
            except Missing as e:
                (j,) = e.args
                stack.extend(token | {j: b} for b in tape[j])
                continue
            if good:
                result[tuple(sorted(token.items()))] += c
    return {a: c % field for a, c in result.items() if c % field}


def insert(B, w, field=3):
    """A row of actual prefix values, with sparse modular-residue addresses."""
    while w:
        j = min(w)
        if j not in B:
            B[j] = {a: x * w[j] % field for a, x in w.items()}
            return True
        r = B[j]
        w = {
            a: v
            for a in w.keys() | r.keys()
            if (v := (w.get(a, 0) - w[j] * r.get(a, 0)) % field)
        }
    return False


class Frontier:
    def __init__(self, rows, pins, stage):
        self.valid = True
        live = []
        for C in rows:
            if any(abs(i) in pins and signed(pins, i) for i in C):
                continue
            r = [i for i in C if abs(i) not in pins]
            if not r:
                self.valid = False
                return
            live.append(r)
        self.order = sorted(
            {abs(i) for r in live for i in r}, key=lambda i: (stage[i], i)
        )
        key = {v: i for i, v in enumerate(self.order)}
        last = {v: i for i, v in enumerate(self.order)}
        self.at = defaultdict(list)
        for r in live:
            i = max(key[abs(j)] for j in r)
            self.at[self.order[i]].append(r)
            for v in r:
                last[abs(v)] = max(i, last[abs(v)])
        self.before = {}
        self.after = {}
        keep = []
        for i, v in enumerate(self.order):
            self.before[v] = tuple(keep)
            keep = [j for j in keep + [v] if last[j] > i]
            self.after[v] = tuple(keep)

    def step(self, v, y, b):
        w = dict(zip(self.before[v], y, strict=True)) | {v: b}
        if valid(w, self.at[v]):
            return tuple(w[t] for t in self.after[v])


def forward(P, forms, mod, tape, U, stats=None, ternary=None, field=3):
    """Read parameters in one order. Keep actual histories spanning the states."""

    def modulus(e):
        return 3 if ternary and e in ternary else mod

    if not P or not U.valid:
        return False
    active = sorted({x for word in P for (a, x), b in word if a == "sum"})
    fixed = {key for word in P for key, b in word if key[0] != "sum"}
    linear = {key for e in active for key in forms[e]}
    keys = [("s", v) for v in U.order]
    # Two equivalent free columns contribute only via their signed sum.
    representatives = set()
    for k in sorted((linear | fixed) - set(keys)):
        if k[0] == "y" and k not in fixed:
            col = tuple(forms[e].get(k, 0) % modulus(e) for e in active)
            if not any(col) or col in representatives:
                continue
            representatives.update(
                (col, tuple(-i % modulus(e) for i, e in zip(col, active, strict=True)))
            )
        keys.append(k)
    last = {
        e: max(
            (i for i, v in enumerate(keys) if forms[e].get(v, 0) % modulus(e)),
            default=-1,
        )
        for e in active
    }
    w = Counter()
    for word, c in P.items():
        keep = tuple((k, b) for k, b in word if k[0] != "sum")
        target = tuple((e, b) for (a, e), b in word if a == "sum")
        if all(last[e] >= 0 or b == 0 for e, b in target):
            w[keep, tuple((e, b) for e, b in target if last[e] >= 0)] += c
    basis = [((), {a: x % field for a, x in w.items() if x % field}, {})]
    peak = 1
    for i, k in enumerate(keys):
        new = defaultdict(dict)
        layer = []
        for boundary, w, prefix in basis:
            for b in tape[k]:
                v = (
                    U.step(k[1], boundary, b)
                    if k[0] == "s" and k[1] in U.before
                    else boundary
                )
                if v is None:
                    continue
                z = Counter()
                for (keep, p), c in w.items():
                    if any(a == k and u != b for a, u in keep):
                        continue
                    remain = []
                    for e, r in p:
                        t = (
                            (r - forms[e].get(k, 0) * b) % modulus(e)
                            if k[0] in ("s", "y", "u")
                            else r
                        )
                        if last[e] != i:
                            remain.append((e, t))
                        elif t:
                            break
                    else:
                        z[tuple((a, u) for a, u in keep if a != k), tuple(remain)] += c
                z = {a: x % field for a, x in z.items() if x % field}
                if insert(new[v], z, field):
                    layer.append((v, z, prefix | {k: b}))
        basis = layer
        peak = max(peak, len(layer))
        if not layer:
            break
    if stats is not None:
        stats.append((len(P), len(keys), peak, len(basis)))
    for boundary, w, prefix in basis:
        assert not boundary and not set(w) - {((), ())}
        if w:
            return prefix
    return False


def target_forms(h, rows, fixed):
    """Particular target plus its homogeneous directions, as affine rows."""
    from answering_small_public_views_of_the_matching_program import close_at, pivots

    basis = pivots(h, rows + close_at(fixed))
    if basis is False:
        return False
    values = {}
    for i in reversed(range(h)):
        if i not in basis:
            values[i] = (0, {("u", i): 1})
            continue
        row = basis[i]
        z = row[-1]
        f = Counter()
        for j in range(i + 1, h):
            if row[j]:
                b, g = values[j]
                z -= row[j] * b
                for key, slope in g.items():
                    f[key] -= row[j] * slope
        values[i] = (z % 3, {k: v % 3 for k, v in f.items() if v % 3})
    return values


class Carrier:
    """One fixed guard vector and one choice of primary data off the large part."""

    def __init__(self, M, G, S, E, x, targets, pins, K, paths, affine=None):
        rows = [M.cnf[c] for i in S for c in M.windows[i]]
        # Propagate all forced carry bits before taking the frontier.
        pins = pins.copy()
        while True:
            old = len(pins)
            for r in rows:
                if any(abs(j) in pins and signed(pins, j) for j in r):
                    continue
                a = [j for j in r if abs(j) not in pins]
                if len(a) == 1:
                    pins[abs(a[0])] = int(a[0] > 0)
            if len(pins) == old:
                break
        self.M, self.G, self.E, self.x, self.pins = M, G, E, x, pins
        self.U = Frontier(rows, pins, K.stage)
        if not self.U.valid:
            return
        self.small = {j for e in E for j in M.bits[e]}
        for i in S:
            self.small.update(abs(a) for c in M.windows[i] for a in M.cnf[c])
        self.small.difference_update(pins)
        self.tape = {("s", v): range(2) for v in self.small}
        for i in sorted(G):
            if M.digits[M.h + i][0] not in pins:
                self.tape["t", i] = tuple(
                    (a, b)
                    for a, b in product(range(2), repeat=2)
                    if targets.get(i, a + b) == a + b
                )
            self.tape["p", i] = range(2)
            self.tape["d", i] = range(9)
        self.forms = {}
        self.ternary = {}
        if affine is not None:
            for i in G:
                if ("t", i) not in self.tape:
                    continue
                del self.tape["t", i]
                key = len(M.edges) + i
                b, f = affine[i]
                self.ternary[key] = b
                self.forms[key] = f
                self.tape["sum", key] = range(3)
                self.tape["order", i] = range(2)
                for k in f:
                    self.tape[k] = range(3)
        self.traffic = defaultdict(dict)
        self.constant = Counter()
        for e in range(len(M.edges)):
            if e not in E:
                self.tape["y", e] = self.tape["sum", e] = range(M.mod)
                self.tape["alt", e] = range(2)
                self.forms[e] = Counter({("y", e): 1})
        for i, path in paths.items():
            for e, d in path:
                self.traffic[e][i] = d
                for other, a in M.ports[i]:
                    if other in E:
                        for r, v in enumerate(M.bits[other]):
                            if v in pins:
                                self.constant[e] -= d * a * (pins[v] << r)
                            else:
                                self.forms[e]["s", v] -= d * a * (1 << r)
                    else:
                        self.forms[e]["y", other] -= d * a
        self.digit = {
            v: (i, j) for i, pair in enumerate(M.digits) for j, v in enumerate(pair)
        }
        self.site = {p: i for i, p in enumerate(M.pay)}
        self.edge = {
            v: (e, r) for e, block in enumerate(M.bits) for r, v in enumerate(block)
        }

    def bits(self, ask):
        M, X = self.M, self.pins

        @cache
        def target(i):
            a, b = M.digits[M.h + i]
            if a in X:
                return X[a], X[b]
            key = len(M.edges) + i
            if key not in self.ternary:
                return ask(("t", i))
            t = (ask(("sum", key)) + self.ternary[key]) % 3
            if t != 1:
                return t // 2, t // 2
            first = ask(("order", i))
            return first, 1 - first

        @cache
        def pay(i):
            if M.pay[i] in X:
                return X[M.pay[i]]
            if target(i)[1] or not any(
                target(abs(q) - 1)[0] == (q > 0) for q in M.rows[i]
            ):
                return 1
            return ask(("p", i))

        @cache
        def label(e):
            r = ask(("sum", e)) + self.constant[e]
            for i, d in self.traffic[e].items():
                r += d * (pay(i) + ask(("d", i)))
            r %= M.mod
            if not r and ask(("alt", e)):
                return M.mod
            return r

        @cache
        def value(v):
            if v in X:
                return X[v]
            if v in self.small:
                return ask(("s", v))
            if v in self.digit:
                i, j = self.digit[v]
                return target(i - M.h)[j]
            if v in self.site:
                return pay(self.site[v])
            if v in self.edge:
                e, r = self.edge[v]
                return (label(e) >> r) & 1
            k, a, b, xor = M.gates[v - M.one - 1]
            assert k == v
            x, y = int(value(abs(a)) == (a > 0)), int(value(abs(b)) == (b > 0))
            return x ^ y if xor else x | y

        return value

    def search(self, tests, chart, stats=None, field=3):
        if not self.U.valid:
            return False

        def view(ask):
            return chart(self.bits(ask), ask)

        P = terms(view, product_test(tests, field), self.tape, field)
        result = forward(
            P, self.forms, self.M.mod, self.tape, self.U, stats, self.ternary, field
        )
        if result is False:
            return False

        @cache
        def ask(key):
            if key[0] == "sum":
                return sum(a * ask(v) for v, a in self.forms[key[1]].items()) % (
                    3 if key[1] in self.ternary else self.M.mod
                )
            return result[key] if key in result else self.tape[key][0]

        w = self.bits(ask)
        word = {v: w(v) for v in range(1, self.M.B + 1)}
        assert valid(word, self.M.cnf)
        out = chart(w, ask)
        assert all(
            sum(c * prod(out(i) for i in r) for r, c in f.items()) % field == 0
            for f in tests
        )
        return word, ask


def isolate(length, rows, frozen, degree):
    """Try to isolate the zero guards by a binary test of bounded degree.

    Rows are ternary constraints, retaining just their homogeneous
    Z parts. Frozen guards cannot change. Return a list of squarefree
    monomials in actual guard indices or None if impossible. Cost
    exponential in length, polynomial at logarithmic length.
    """
    free = [i for i in range(2 * length) if i not in frozen]
    # Vary only whole, free pairs. If one separator existed, translating
    # it would span all functions of a ternary kernel with these coordinates.
    complete = [i for i in range(length) if not {2 * i, 2 * i + 1}.intersection(frozen)]
    n = len(complete)
    r = sum(any(row.get(i, 0) % 3 for i in complete) for row, _ in rows)
    dim = sum((1 << i) * comb(n, i) for i in range(min(degree, n) + 1))
    if 3 ** max(n - r, 0) > dim:
        return None
    coords = [
        [row.get(i // 2, 0) for i in free]
        for row, _ in rows
        if any(j < length for j in row)
    ]
    if len(coords) == 1 and 3 * (degree + 1) <= len(free):
        # Every three positions contain a nonempty zero sum modulo three.
        return None
    width = 1 << len(free)
    powers = sum(1 << i for i in range(width) if i.bit_count() <= degree)
    basis = {}
    # Nonzero points must evaluate the separator to zero. An evaluation
    # is the indicator of all allowed submonomials of its support.
    for z in range(1, width):
        if any(
            sum(v for i, v in enumerate(linear) if (z >> i) & 1) % 3
            for linear in coords
        ):
            continue
        row = 1
        for i in range(len(free)):
            if (z >> i) & 1:
                row |= row << (1 << i)
        row &= powers
        while row:
            j = row.bit_length() - 1
            if not j:
                return None
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    # Back substitute with the constant coefficient forced to one.
    f = 1
    for j in sorted(basis):
        if (f & basis[j]).bit_count() & 1:
            f |= 1 << j
    return [
        tuple(v for i, v in enumerate(free) if (z >> i) & 1)
        for z in range(width)
        if (f >> z) & 1
    ]


def blocks(A, pins, targets, linear, degree, K, field=3):
    """Generate parameter spaces covering all nonzero extensions.

    Linear inputs are echelon rows on Z followed by T, so counting rows
    with an entry on Z gives the rank of the projection to those columns.
    The threshold checks include the actual guards a given pin might change.
    """
    M, N, L = A.M, A.count, A.length
    if pins.get(M.one, 1) != 1:
        return
    G, S, E, T = K.prepare(pins)
    if len({i % N for i in G}) != N:
        yield None
        return
    rank = sum(any(i < L for i in row) for row, _ in linear)
    owners = A.owners()
    assert field in (2, 3)
    frozen = {owners[i] for i in pins if i in owners}
    if field == 3:
        outside = 2 * (rank + 2 * degree) + len(frozen) >= N
    else:
        outside = isolate(L, linear, frozen, 2 * degree) is not None
    if outside:
        yield None
        return
    Ts = sorted(T)
    ss = sorted(S)
    lists = [
        tuple(
            (u, v)
            for u, v in product(range(2), repeat=2)
            if targets.get(i, u + v) == u + v
        )
        for i in Ts
    ]
    for a in product(range(2), repeat=N):
        if not any(a):
            continue
        constraints = []
        consistent = True
        for row, b in linear:
            zpart = sum(c * (a[2 * i] + a[2 * i + 1]) for i, c in row.items() if i < L)
            rest = {i - L: c for i, c in row.items() if i >= L}
            if rest:
                constraints.append((rest, (b - zpart) % 3))
            elif (b - zpart) % 3:
                consistent = False
                break
        if not consistent:
            continue
        x = [a[i % N] for i in range(M.h)]
        path = routes(M, G, x, 450 * L)
        if path is None:
            yield None
            return
        for t in product(*lists):
            fixed = {M.one: 1}
            ok = True
            for i, (b, c) in list(enumerate((v, 0) for v in x)) + [
                (M.h + i, w) for i, w in zip(Ts, t, strict=True)
            ]:
                p, q = M.digits[i]
                fixed[p] = b
                fixed[q] = c
                for r, v in enumerate(M.trits[i]):
                    fixed[abs(v)] = int((v > 0) == (r == b + c))
                if any(
                    fixed[j] != pins.get(j, fixed[j])
                    for j in (p, q, *map(abs, M.trits[i]))
                ):
                    ok = False
                    break
            if not ok:
                continue
            affine = None
            if constraints:
                frozen = {i: b + c for i, (b, c) in zip(Ts, t, strict=True)}
                affine = target_forms(M.h, constraints, targets | frozen)
                if affine is False:
                    continue
            for pay in product(range(2), repeat=len(ss)):
                w = fixed | dict(zip((M.pay[i] for i in ss), pay, strict=True))
                if any(w[v] != pins.get(v, w[v]) for v in (M.pay[i] for i in ss)):
                    continue
                if any(not valid(w, [M.cnf[j], M.cnf[M.h + j]]) for j in ss):
                    continue
                U = Carrier(M, G, S, E, x, targets, pins | w, K, path, affine)
                if U.U.valid:
                    yield U


def cost(tests):
    return sum(max((len(t) for t in f), default=0) for f in tests)


def circuit(A, pins, tests, targets=None, linear=(), stats=None, field=3):
    """Use the actual Boolean gate names of the compact program."""
    from answering_small_public_views_of_the_matching_program import Scopes, independent

    linear = independent(A.length + A.M.h, linear)
    if linear is False:
        return False
    for T in blocks(A, pins, targets or {}, linear, cost(tests), Scopes(A.M), field):
        if T is None:
            return
        z = T.search(tests, lambda w, _ask: w, stats, field)
        if z:
            assert valid(z[0], A.extra)
            return z[0]
    return False
