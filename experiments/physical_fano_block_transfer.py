"""Contract the printed 228-row Fano source block, retaining both core bits and ternary colors."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random

from sampler_local_views import mgg_edges

from gram_on_a_linear_nae_core import EDGES, INCIDENCES, copy, source, stretch
from interior_selector_marginal import IDENTITY, W, bridge, mul, power, private
from native_loss_on_the_physical_fano_chain import controls

BITS = (0, 1)
LEFT, RIGHT = copy(0, 0), copy(2, 0)


@dataclass(frozen=True)
class Term:
    kind: str
    index: int
    sites: tuple


def serial(parts):
    head, *rest = parts
    for item in rest:
        head = (head, item)
    return head


def printed_block():
    rows, packets = source()
    row_index = {tuple(row): i for i, row in enumerate(rows)}

    def pin(i):
        return Term("pin", i, (i,))

    def row(i):
        return Term("row", i, tuple(rows[i]))

    def panel(kind):
        items = [pin(v) for p in range(4) if (v := copy(kind, p)) not in (LEFT, RIGHT)]
        for ports, exterior in packets[4*kind:4*kind+4]:
            ids = [i for i, r in enumerate(rows) if set(r).intersection(exterior)]
            assert len(ids) == 6 and all(rows[i][0] in ports for i in ids)
            items.append(serial([*(pin(v) for v in exterior), *(row(i) for i in ids)]))
        return serial(items)

    panels = [panel(kind) for kind in range(3)]
    for e, ends in enumerate(EDGES):
        items = [panel(3+e)]
        items.extend(row(row_index[copy(ends[0], p), copy(ends[1], p), copy(3+e, p)])
                     for p in range(4))
        for endpoint in ends:
            incidence = INCIDENCES.index((endpoint, 3+e))
            for shift in range(3):
                start = 12+12*incidence+4*shift
                items.append(serial([pin(rows[start][2]), *(row(i) for i in range(start, start+4))]))
        panels.append(serial(items))
    tree = serial([*panels, pin(RIGHT)])
    flat = list(leaves(tree))
    assert sorted(t.index for t in flat if t.kind == "row") == list(range(228))
    assert sorted(t.index for t in flat if t.kind == "pin") == list(range(2, 139))
    return tree


def leaves(tree):
    if isinstance(tree, Term):
        yield tree
    else:
        for child in tree:
            yield from leaves(child)


def projection(source_sites, chosen):
    indexes = [0]
    for v in source_sites:
        flag = 1 << chosen.index(v) if v in chosen else 0
        indexes += [x | flag for x in indexes]
    return indexes


def contract(tree, leaf_value, add, multiply, zero, fixed=None):
    """Multiply in ring order. Sum a raw bit precisely where its last external incidence disappears."""
    fixed = {} if fixed is None else fixed
    counts = Counter(abs(v) for t in leaves(tree) for v in t.sites)
    largest = 0

    def visit(node):
        nonlocal largest
        if isinstance(node, Term):
            used = Counter(abs(v) for v in node.sites)
            live = sorted(v for v in used if v not in fixed)
            table = []
            for mask in range(1 << len(live)):
                bits = {v: (mask >> j) & 1 for j, v in enumerate(live)}
                bits.update(fixed)
                values = tuple(bits[abs(s)] ^ (s < 0) for s in node.sites)
                table.append(leaf_value(node, values))
            return used, live, table
        a, left, x = visit(node[0])
        b, right, y = visit(node[1])
        used = a+b
        joint = sorted(set(left) | set(right))
        largest = max(largest, len(joint))
        keep = [v for v in joint if v in (LEFT, RIGHT) or used[v] < counts[v]]
        out = [zero] * (1 << len(keep))
        for i, j, h in zip(projection(joint, left), projection(joint, right), projection(joint, keep)):
            out[h] = add(out[h], multiply(x[i], y[j]))
        return used, keep, out

    _, sites, result = visit(tree)
    assert sites == [v for v in (LEFT, RIGHT) if v not in fixed]
    return result, largest


def connector(k, demand=0):
    return [[v//3 for v in row] for row in bridge(k, demand)]


def compact(mat):
    # Restriction to (1,0,0),(0,1,1), and the eigenvalue on (0,1,-1).
    (a, b, bb), (c, d, e), (cc, ee, dd) = mat
    assert (b, c, d, e) == (bb, cc, dd, ee)
    return a, 2*b, c, d+e, d-e


class Physical:
    def __init__(self, repetitions, spacer, pin_roles, clause_roles, modulus=None):
        self.repeat, self.spacer = repetitions, spacer
        self.pins, self.clauses = pin_roles, clause_roles
        self.mod = modulus
        self.zero = (0, 0, 0, 0, 0)
        self.first = compact(connector(spacer-1))

    def reduce(self, entries):
        return tuple(entries) if self.mod is None else tuple(v % self.mod for v in entries)

    def plus(self, a, b):
        return self.reduce(x+y for x, y in zip(a, b))

    def times(self, x, y):
        a, b, c, d, e = x
        f, g, h, i, j = y
        return self.reduce((a*f+b*h, a*g+b*i, c*f+d*h, c*g+d*i, e*j))

    @lru_cache(maxsize=None)
    def run(self, truth, final):
        ordinary = mul(private(truth), connector(self.spacer))
        tail = mul(private(truth), connector(1 if final else self.spacer))
        return self.reduce(compact(mul(power(ordinary, self.repeat-1), tail)))

    @lru_cache(maxsize=None)
    def gate(self, selector, values):
        total = self.zero
        for g in BITS:
            mat = compact(IDENTITY)
            for bit in controls(selector, *values, g):
                mat = self.times(mat, self.run(bit, False))
            total = self.plus(total, mat)
        return total

    def factor(self, term, values):
        if term.kind == "pin":
            return self.run(int(self.pins[term.index] or not values[0]), term.index == RIGHT)
        s, t = self.clauses[term.index]
        return self.times(self.gate(s, values), self.gate(t, tuple(1-x for x in values)))

    def transfer(self, tree, fixed=None):
        entries, width = contract(tree, self.factor, self.plus, self.times, self.zero, fixed)
        return [self.times(self.first, mat) for mat in entries], width


def direct_controls(term, values, model):
    """Expand the five literal clauses in the original three-color basis."""
    if term.kind == "pin":
        truths = [int(model.pins[term.index] or not values[0])] * model.repeat
        result = IDENTITY
        for i, truth in enumerate(truths):
            k = 1 if term.index == RIGHT and i == len(truths)-1 else model.spacer
            result = mul(result, mul(private(truth), connector(k)))
        return result
    pair = IDENTITY
    for sign, selector in enumerate(model.clauses[term.index]):
        first, second, third = [x ^ sign for x in values]
        total = [[0]*3 for _ in range(3)]
        for gate in BITS:
            demand = selector & (1-first)
            truth = [int((selector, 1-first) != (a, b) or gate == demand)
                     for a, b in product(BITS, repeat=2)]
            truth.append(int(not gate or second or third))
            mat = IDENTITY
            for flag in truth:
                mat = mul(mat, power(mul(private(flag), connector(model.spacer)), model.repeat))
            total = [[total[i][j]+mat[i][j] for j in range(3)] for i in range(3)]
        pair = mul(pair, total)
    return pair


def check_physical(tree):
    rng = Random(132823)
    flat, prime = list(leaves(tree)), 1000003
    full, comparisons = [], 0
    for phase in (0, 1, None):
        pins = {i: rng.randrange(2) if phase is None else phase for i in range(1, 139)}
        roles = [tuple(rng.randrange(2) if phase is None else phase for _ in BITS) for _ in range(228)]
        model = Physical(1, 2, pins, roles, prime)
        all_entries, width = model.transfer(tree)
        left = model.transfer(tree, {5: 0})[0]
        right = model.transfer(tree, {5: 1})[0]
        assert [model.plus(a, b) for a, b in zip(left, right)] == all_entries
        full.append((width, all_entries[0][0]))
        free = (5, 25, 43)
        fixed = {i: rng.randrange(2) for i in range(1, 139) if i not in (LEFT, RIGHT, *free)}
        partial = model.transfer(tree, fixed)[0]
        literal = [[0]*5 for _ in range(4)]
        cache = {}
        for u, v, *extra in product(BITS, repeat=2+len(free)):
            word = {**fixed, LEFT: u, RIGHT: v, **dict(zip(free, extra))}
            mat = connector(1)
            for term in flat:
                values = tuple(word[abs(a)] ^ (a < 0) for a in term.sites)
                key = (term, values)
                if key not in cache:
                    cache[key] = direct_controls(term, values, model)
                mat = [[z % prime for z in row] for row in mul(mat, cache[key])]
            for j, value in enumerate(compact(mat)):
                literal[u+2*v][j] += value
        assert [model.reduce(row) for row in literal] == partial
        comparisons += 4*9
    return full, comparisons


def check_donor_order(tree):
    rows, packets = source()
    _, exterior = packets[12]
    measured = exterior[0]
    donors = [v for _, other in packets if other != exterior for v in other][:32]
    ordinary = []
    target = []
    for term in leaves(tree):
        if term.kind == "pin":
            units = [("pin", term.index)]
        else:
            units = [("gate", term.index, sign, j) for sign in BITS for j in range(5)]
        ordinary.extend(units)
        if measured in map(abs, term.sites):
            target.extend(units)
    assert len(target) == 31 and len(set(donors)) == 32 and LEFT not in donors
    assert all(sum(v in map(abs, row) for row in rows) == 3 for v in donors)
    prefix = []
    for v, unit in zip(donors[:-1], target, strict=True):
        prefix.extend([("pin", v), unit])
    prefix.append(("pin", donors[-1]))
    assert len(set(prefix)) == 63 and set(prefix) <= set(ordinary)
    used = set(prefix)
    full = prefix + [unit for unit in ordinary if unit not in used]
    assert Counter(full) == Counter(ordinary) and len(full) == 137+456*5
    return len(prefix), len(full)


def check_selector_charts():
    """A two-row native chain with nine Margulis selectors, two gates per row, and one true seam."""
    states = list(product(BITS, range(3)))
    edges = mgg_edges(3)

    @lru_cache(maxsize=None)
    def segment(words, probe=False):
        total = [[0]*3 for _ in range(3)]
        for word in words:
            mat = connector(1)
            for i, truth in enumerate(word):
                last = i == len(word)-1
                mat = mul(mat, mul(private(truth, probe), connector(1 if last else 2, int(last and probe))))
            total = [[a+b for a, b in zip(left, right)] for left, right in zip(total, mat)]
        return total

    @lru_cache(maxsize=None)
    def source_packet(pin, pos, neg, x, y, step):
        literals = (1-x, y, 0) if step == 0 else (x, 1-y, 0)
        words = []
        for g, h in product(BITS, repeat=2):
            pair = controls(pos, *literals, g) + controls(neg, *(1-v for v in literals), h)
            words.append((int(pin or not y),) + pair)
        return segment(tuple(words))

    def tables(t):
        initial = [segment(((int(t[0] or not x),),)) for x in BITS]
        work = [[[source_packet(t[step+1], t[4+2*step], t[5+2*step], x, y, step)[a][b]
                  for y, b in states] for x, a in states] for step in range(2)]
        # Fourth raw site is fixed at zero, with its own pin. Nine rewards and all actual edges follow.
        tail = segment(((1,),))
        for selector in t:
            tail = mul(tail, segment(((1,), (selector,))))
        for u, v in edges:
            tail = mul(tail, segment(((int(not t[u] or t[v]), int(not t[v] or t[u])),)))
        tail = mul(tail, segment(((t[0],),), True))
        return initial, work, tail

    def split_steps(work, tail, seam):
        h = [tail[color][seam] for _, color in states]
        steps = []
        for w in reversed(work):
            base = [min(row[j] for row in w)*z for j, z in enumerate(h)]
            refresh = [Fraction(z, 8*sum(base)) for z in base]
            kernels = []
            for row in w:
                weights = [a*b for a, b in zip(row, h)]
                kernels.append([Fraction(z, sum(weights)) for z in weights])
            h = [sum(a*b for a, b in zip(row, h)) for row in w]
            assert all(p >= f for row in kernels for p, f in zip(row, refresh))
            steps.append((kernels, refresh))
        steps.reverse()
        (p, f), (r, g) = steps
        end = [[sum(f[j]*r[j][k]+(p[i][j]-f[j])*g[k] for j in range(6))
                for k in range(6)] for i in range(6)]
        assert all(row == end[0] for row in end) and sum(end[0]) == 1-Fraction(7, 8)**2
        return [[[fresh[j]/row[j] for j in range(6)] for row in kernel] for kernel, fresh in steps]

    checks = 0
    for b in BITS:
        _, reference, suffix = tables((b,)*9)
        splits = [split_steps(reference, suffix, seam) for seam in range(3)]
        for mask in (0, 1, 19, 85, 170):
            t = tuple(b ^ ((mask >> i) & 1) for i in range(9))
            assert 2*sum(x != b for x in t) < 9
            initial, work, tail = tables(t)
            # Direct contraction closes the physical color ring at each of 3 possible seams.
            for seam, (f, g) in enumerate(splits):
                total = good = bad = 0
                for i, (x, c) in enumerate(states):
                    for j in range(6):
                        for k, (_, d) in enumerate(states):
                            mass = initial[x][seam][c]*work[0][i][j]*work[1][j][k]*tail[d][seam]
                            first, second = f[i][j], g[j][k]
                            good += mass*(first+(1-first)*second)
                            bad += mass*(1-first)*(1-second)
                            total += mass
                assert good > 0 and bad > 0 and good+bad == total
                checks += 1
    return checks


def strength_checks():
    rho = Fraction(W+2, W-1)
    t = Fraction(1, 2**95)
    # (1+t)^m <= 1/(1-m*t) where m*t<1.
    assert rho**2*(512*5**24+2**136*2*t)/(1-456*t) < 520*5**24
    assert 520*rho**2 < 8*257
    assert 4*rho**6/(1-592*t) < 8
    assert (Fraction(7, 8)**1024)/(1-Fraction(7, 8)**1024) < Fraction(1, 2**90)
    assert 3*Fraction(1, 2**96) < Fraction(1, 2**90)
    assert 33*(4*1024+2)*594+594+8 < 2**28
    assert Fraction((2**28)**2, 2**90) < Fraction(1, 1000)


if __name__ == "__main__":
    block = printed_block()
    stretch(source()[0], 2)
    perfect, width = contract(block, lambda t, v: int(t.kind == "pin" or len(set(v)) > 1),
                              int.__add__, int.__mul__, 0)
    assert perfect == [5**24*n for n in (257, 512, 512, 257)]
    print("Perfect counts divided by 5^24, peak raw bits in a contraction:", [n//5**24 for n in perfect], width)
    print("Full transfers modulo 1000003 (width, first entry), literal boundary entries:", check_physical(block))
    print("Measured units with donors and full unit count:", check_donor_order(block))
    print("Exact selector, seam and marked-group normalizations:", check_selector_charts())
    strength_checks()
    print("Original-strength refresh and selector-activity inequalities passed.")
