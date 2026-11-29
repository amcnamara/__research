"""Build proper five-occurrence inputs and evaluate their folded quantum rows exactly."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb

from check_quantum_memory_in_the_folded_pivot_test import retained_pair
from check_visible_questions_in_the_folded_pivot_test import all_subsets
from contextual_plane_relaxation import (
    BITS3, I4, ZERO, add, mul, observable, scale, square_contexts, trace,
)


UNIT = scale(8, I4)
DEN = 16**3


class Formula:
    def __init__(self):
        self.ops = [None]
        self.bits = [None]
        self.rows = []

    def site(self, operator, bit):
        self.ops.append(operator)
        self.bits.append(bit)
        return len(self.ops) - 1

    def loss(self):
        return sum(not any(self.bits[abs(v)] ^ (v < 0) for v in row) for row in self.rows)


def signed(site, negate):
    return -site if negate else site


def square_sites(formula, contexts, *, scalar=False):
    sites = {}
    for indices, _, matrices, _ in contexts[:3]:
        for i, matrix in zip(indices, matrices):
            sites[i] = formula.site(UNIT if scalar else scale(8, matrix), 0)
    return sites


def guarded(old_rows, contexts, *, old_word=None, scalar_satisfied_squares=False):
    form = Formula()
    for site in range(1,1+max(abs(v) for row in old_rows for v in row)):
        bit=0 if old_word is None else old_word[site]
        form.site(scale(1-2*bit,UNIT),bit)
    for old in old_rows:
        old_bits = tuple(form.bits[abs(v)] ^ (v<0) for v in old)
        square = square_sites(form, contexts, scalar=scalar_satisfied_squares and any(old_bits))
        for indices, parity, _, projectors in contexts:
            for missing in BITS3:
                if sum(missing) % 2 == parity:
                    continue
                guard = [signed(square[i], b) for i, b in zip(indices, missing)]
                literal_words = [old_bits + tuple(x ^ b for x, b in zip(w, missing)) for w in BITS3]
                hs = []
                for stop in (2, 3, 4):
                    values = [int(not any(w[:stop])) for w in literal_words]
                    hs.append(form.site(observable(projectors, values), values[0]))
                a, b, c = old
                d, e, f = guard
                u, v, w = hs
                form.rows.extend(((a, b, u), (-u, c, v), (-v, d, w), (-w, e, f)))
    assert len(form.rows) == 96*len(old_rows)
    return form


def small_square(contexts):
    form = Formula()
    square = square_sites(form, contexts)
    for indices, parity, _, _ in contexts:
        for missing in BITS3:
            if sum(missing) % 2 != parity:
                form.rows.append(tuple(signed(square[i], b) for i, b in zip(indices, missing)))
    assert len(form.rows) == 24 and form.loss() == 1
    return form


def regularize(source):
    target = Formula()
    clones = defaultdict(list)
    for row in source.rows:
        local = []
        for v in row:
            name = abs(v)
            clone = target.site(source.ops[name], source.bits[name])
            clones[name].append(clone)
            local.append(signed(clone, v < 0))
        target.rows.append(tuple(local))
    pads = []
    for cycle in clones.values():
        assert len(cycle) >= 2
        for x, y in zip(cycle, cycle[1:] + cycle[:1]):
            pad = target.site(UNIT, 0)
            pads.append(pad)
            target.rows.extend(((-x, y, pad), (-x, y, -pad)))
    for j in range(0, len(pads), 3):
        a, b, c = pads[j:j+3]
        target.rows.extend(((-a, -b, -c), (-a, -b, c), (-a, b, -c)))
    uses = Counter(abs(v) for row in target.rows for v in row)
    assert set(uses.values()) == {5} and len(uses) == len(target.ops)-1
    assert all(len(set(map(abs, row))) == 3 for row in target.rows)
    assert len(target.rows) == 10*len(source.rows) and source.loss() == target.loss()
    return target


@cache
def atoms(operators):
    for a, b in combinations(operators, 2):
        assert mul(a, b) == mul(b, a)
    block = []
    for y in range(8):
        result = I4
        for i, op in enumerate(operators):
            result = mul(result, add(UNIT, scale(1-2*((y >> i) & 1), op)))
        assert mul(result, result) == scale(DEN, result)
        block.append(result)
    assert tuple(map(sum, zip(*block))) == scale(DEN, I4)
    assert all(mul(a, b) == ZERO for a, b in combinations(block, 2))
    return tuple(block)


def scope_and_missing(row):
    scope = tuple(sorted(map(abs, row)))
    return scope, sum(1 << i for i, v in enumerate(scope) if -v in row)


def audit_rows(form, counts):
    by_name = defaultdict(list)
    scopes = defaultdict(set)
    for row in form.rows:
        scope, missing = scope_and_missing(row)
        block = atoms(tuple(form.ops[v] for v in scope))
        assert block[missing] == ZERO
        scopes[scope].add(missing)
        for i, v in enumerate(scope):
            zero_atom = tuple(map(sum, zip(*(a for y, a in enumerate(block) if not (y >> i & 1)))))
            assert zero_atom == scale(DEN//16, add(UNIT, form.ops[v]))
            by_name[v].append((block, i))
        counts["proper native clauses with zero forbidden projector"] += 1
    for name, records in by_name.items():
        # Every two contexts for this *same named clone* yield identical projected bits on a Bell pair.
        assert len(records) == 5
        for (block, i), (second, j) in combinations(records, 2):
            for y, a in enumerate(block):
                for z, b in enumerate(second):
                    if a != ZERO and b != ZERO and ((y >> i) ^ (z >> j)) & 1:
                        assert mul(a, b) == ZERO
            counts["Bell consistencies between named clause contexts"] += 1
    assert any(len(m) > 1 for m in scopes.values())
    return by_name


@cache
def mask_rows(missing, position, f):
    labels = tuple(y for y in range(8) if y != missing)
    domain = 255 ^ (1 << missing)
    forced = sum(1 << y for y in labels if f >> ((y >> position) & 1) & 1)
    optional = domain ^ forced
    rows = Counter()
    top = 1 << (domain.bit_length()-1)
    for extra in all_subsets(optional):
        shift = forced | extra
        weight = 8**forced.bit_count() * 7**(optional^extra).bit_count()
        for a in all_subsets(domain ^ top):
            second = a ^ shift
            b = min(second, domain ^ second)
            rows[a, b, int(b != second)] += weight
    assert sum(rows.values()) == 64*8**7
    return rows


def parity_average(rows, blocks):
    hist = Counter()
    for (r, a, b, phase), mass in rows.items():
        for y, atom in enumerate(blocks[r]):
            if atom != ZERO:
                hist[atom] += mass*(1-2*((((a ^ b) >> y) & 1) ^ phase))
    return tuple(F(sum(w*atom[i] for atom, w in hist.items()), DEN*sum(rows.values()))
                 for i in range(16))


def star_price(m, paired, positive, negative):
    """Expected exact optimized native loss per row, with mutually exclusive matched trials."""
    diff = {0: F(1)}
    for i in range(m):
        both = 0 if i < paired else positive*negative
        step = {-1: negative-both, 0: 1-positive-negative+2*both, 1: positive-both}
        assert all(v >= 0 for v in step.values())
        updated = Counter()
        for old, prob in diff.items():
            for change, weight in step.items():
                updated[old+change] += prob*weight
        diff = updated
    assert sum(diff.values()) == 1
    return (m*(positive+negative)-sum(abs(i)*p for i, p in diff.items()))/(4*m)


def loss_thresholds(counts):
    m = 15
    b = [F(comb(m, i)*3**(m-i), 4**m) for i in range(m+1)]
    uniform = sum(min(i, j)*a*b[j] for i, a in enumerate(b) for j in range(m+1))/(2*m)
    tie = sum(F(comb(m-1, i)*3**(m-1-i), 4**(m-1))**2 for i in range(m))
    assert uniform == F(27065987806868645, 288230376151711744) > F(3, 32)
    for paired in range(m + 1):
        peak = star_price(m, paired, F(1, 4), F(1, 4))
        for j in range(9):
            q = F(j, 8)
            assert star_price(m, paired, q/2, (1-q)/2) <= peak
            counts["whole 15+15 ideal word prices"] += 1
        if paired == 0:
            assert peak == uniform
        if paired == 1:
            assert peak == uniform - tie/(32*m) == F(101106396179596981, 1080863910568919040)
            assert F(3, 32)-peak > F(1, 5000)
        if paired == m:
            assert peak == F(1, 8)-F(comb(2*m, m), 4*4**m) == F(23859587, 268435456)


def port_print(form, port, counts):
    selected = [scope_and_missing(row) for row in form.rows if port in map(abs, row)]
    assert len(selected) == 5
    blocks = [atoms(tuple(form.ops[v] for v in scope)) for scope, _ in selected]
    pairs = []
    for f in range(4):
        side = Counter()
        for r, (scope, missing) in enumerate(selected):
            for key, w in mask_rows(missing, scope.index(port), f).items():
                side[(r, *key)] += w
        pairs.append(side)
        counts["raw signed complement-pair types"] += len(side)
    initial = sum(pairs[0].values())
    retained = []
    for f in (0, 1):
        mean = [parity_average(pairs[i], blocks) for i in (f, 3 ^ f)]
        opposite = trace(mul(*mean))/4
        assert opposite == -F(3, 4)  # Independent levels fixed at e=1/8, opposite left tables.
        sides, k = retained_pair(pairs[f], pairs[3 ^ f])
        if k:
            assert all(a != b for side in sides for _, a, b, _ in side)
            corrected = [parity_average(side, blocks) for side in sides]
            a, b = [trace(c)/4 for c in corrected]
            c = trace(mul(*corrected))/4
            word = {(s, t, u, v): (1+s*t*a+u*v*b+s*t*u*v*c)/16
                    for s, t, u, v in product((-1, 1), repeat=4)}
            assert min(word.values()) >= 0 and sum(word.values()) == 1
            assert sum(p for (s, t, u, v), p in word.items() if s == t and u == v) == 0
            plus = sum(p for (s, t, _, _), p in word.items() if s == t == 1)
            minus = sum(p for (_, _, u, v), p in word.items() if u == v == 1)
            assert (plus, minus) == ((1+a)/4, (1+b)/4)
            assert star_price(15, 1, plus, minus) <= F(101106396179596981, 1080863910568919040)
            assert star_price(15, 15, plus, minus) <= F(23859587, 268435456)
            counts["retained four-bit probabilities"] += len(word)
            counts["exact 30-row retained-pivot prices"] += 2
            retained.append((k, c))
    survival = F(sum(k for k, _ in retained), 2*initial)
    parity = sum(k*p for k, p in retained)/sum(k for k, _ in retained)
    assert (1+parity)/2 <= F(1, 8)/survival
    assert parity < -F(1, 2)
    counts["complete opposite-row parity projections before trimming"] += 2
    return survival, parity


def two_repetitions(form, counts):
    """Two copies with reversed order and the complete eight-level schedule at delta=1/8."""
    ports = []
    seen = set()
    for v, op in enumerate(form.ops[1:], 1):
        if op not in (UNIT, scale(-1, UNIT)) and op not in seen:
            ports.append(v)
            seen.add(op)
            if len(ports) == 2:
                break
    assert len(ports) == 2
    coarse = []
    for port in ports:
        records = [scope_and_missing(row) for row in form.rows if port in map(abs, row)]
        (sa, _), (sb, _) = records[0], records[-1]
        first, second = [atoms(tuple(form.ops[v] for v in scope)) for scope in (sa, sb)]
        projected = Counter()
        for y, a in enumerate(first):
            for z, b in enumerate(second):
                weight = F(trace(mul(a, b)), 4*DEN**2)
                assert weight >= 0
                if weight:
                    x = y >> sa.index(port) & 1
                    assert x == (z >> sb.index(port) & 1)
                    projected[x] += weight
        assert projected == {0: F(1, 2), 1: F(1, 2)}
        coarse.append(projected)
    delta = F(1, 8)
    levels = [delta*(delta**71/2**35)**i for i in range(8)]
    for a, b in product(levels, repeat=2):
        error = 0
        for f in range(16):
            for x, p in coarse[0].items():
                for y, q in coarse[1].items():
                    # Sort copy labels on both quantum devices, even when a row lists them in reverse.
                    index = x + 2*y
                    reverse = [y, x]
                    assert index == reverse[1] + 2*reverse[0]
                    error += p*q*(b if f >> index & 1 else a)/16
                counts["two-round scheduled projected-label tests"] += 1
        assert error == (a+b)/2


def test_cycles(counts):
    for n in range(2, 14):
        for bits in product((0, 1), repeat=n):
            bad = sum(a > b for a, b in zip(bits, bits[1:] + bits[:1]))
            assert min(sum(bits), n-sum(bits)) <= (n//2)*bad
            counts["directed cycle repairs"] += 1


def main():
    counts = Counter()
    contexts = square_contexts()
    all_corners = [tuple(signed(i+1, b) for i, b in enumerate(word)) for word in BITS3]
    fixtures = (small_square(contexts), guarded([(-1, 2, 3)], contexts), guarded(all_corners, contexts))
    assert [f.loss() for f in fixtures] == [1, 0, 1]
    for source in fixtures:
        form = regularize(source)
        audit_rows(form, counts)
        for trivial in (False, True):
            port = next(i for i, op in enumerate(form.ops[1:], 1) if (op in (UNIT, scale(-1, UNIT))) == trivial)
            survival, parity = port_print(form, port, counts)
            print(f"{len(form.rows):,} clauses, port {port}, retained {float(survival):.8f}, "
                  f"four-bit parity {float(parity):.8f}, named loss {form.loss()}")
    test_cycles(counts)
    loss_thresholds(counts)
    two_repetitions(regularize(fixtures[0]), counts)
    for category, count in counts.items():
        print(f"{count:,} {category}")


if __name__ == "__main__":
    main()
