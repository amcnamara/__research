"""Finite controls for source-derived assignment lists and physical majority fibres."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def parity(word):
    return word.bit_count() % 2


def reduced(word, pivots):
    for value in sorted(pivots.values(), reverse=True):
        word = min(word, word ^ value)
    return word


def insert(word, pivots):
    word = reduced(word, pivots)
    if word:
        pivots[word.bit_length() - 1] = word


def span(rows):
    values = {0}
    for row in rows:
        values.update(v ^ row for v in list(values))
    return values


def popular(sites, threshold):
    counts = Counter(x ^ y for x in sites for y in sites)
    pivots = {}
    for v, count in sorted(counts.items()):
        if count >= threshold * len(sites):
            insert(v, pivots)
    return pivots


def small_sets():
    comparisons = moments = 0
    subs = {frozenset(span(b)) for r in range(4) for b in combinations(range(1, 8), r)}
    for bits in range(1, 256):
        sites = {v for v in range(8) if bits >> v & 1}
        for threshold in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            g = popular(sites, threshold)
            assert 2 ** (len(g) * threshold.numerator) <= len(sites) ** threshold.denominator
            gs = span(g.values())
            kg = len({reduced(v, g) for v in sites})
            for hs in subs:
                kh = len({min(v ^ h for h in hs) for v in sites})
                rho = Fraction(len(sites), len(hs) * kh)
                if rho > threshold:
                    assert kg <= kh * len(hs) // len(gs & hs)
                    assert kg * (rho - threshold) <= kh * (1 - threshold)
                    comparisons += 1
        for t in (1, 2, 3):
            weights = {x: 1 + (bits + x) % 4 for x in sites}
            sums = Counter({0: 1})
            for _ in range(t):
                new = Counter()
                for old, mass in sums.items():
                    for x, w in weights.items():
                        new[old ^ x] += mass * w
                sums = new
            weight = sum(weights.values())
            collision = sum(m * m for m in sums.values())
            assert collision * len(sums) >= weight ** (2 * t)
            for u in range(8):
                # Translation of the underlying affine target before sampling.
                power_total = sum(
                    sum((-1) ** parity((u ^ z) & x) * w for x, w in weights.items()) ** (2 * t)
                    for z in range(8)
                )
                assert power_total == 8 * collision
                moments += 1
    return comparisons, moments


def punctured():
    rng = Random(709)
    h, q = 4, 6
    sites = {(1 << (h + i)) ^ j for i in range(q) for j in rng.sample(range(1 << h), 13)}
    exact = popular(sites, 1)
    approximate = popular(sites, Fraction(1, 2))
    assert not exact and span(approximate.values()) == set(range(1 << h))
    cosets = {reduced(v, approximate) for v in sites}
    assert len(cosets) == q
    return len(sites), len(exact), len(approximate), len(cosets)


class Formula:
    def __init__(self):
        self.sites = 0
        self.clauses = []

    def fresh(self):
        self.sites += 1
        return self.sites

    def add(self, *literals):
        assert len(literals) == len({abs(v) for v in literals}) == 3
        self.clauses.append(tuple(literals))

    def relation(self, variables, allowed):
        for pattern in product(range(2), repeat=3):
            if not allowed(*pattern):
                self.add(*(v if b == 0 else -v for v, b in zip(variables, pattern)))


def value(word, site):
    return word >> (site - 1) & 1


def false_clause(word, clause):
    return all(value(word, abs(lit)) == (lit < 0) for lit in clause)


def passed(word, clauses):
    return not any(false_clause(word, c) for c in clauses)


def table_chart(formula):
    forbidden = {}
    for row in formula.clauses:
        scope = tuple(sorted(abs(i) for i in row))
        pattern = sum(((-v in row) << j) for j, v in enumerate(scope))
        forbidden.setdefault(scope, set()).add(pattern)
    pivots = {}
    const = 1 << formula.sites
    for scope, bad in forbidden.items():
        good = set(range(8)) - bad
        assert good
        for mask in range(1, 8):
            outputs = {parity(mask & z) for z in good}
            if len(outputs) == 1:
                eq = sum(1 << (site - 1) for j, site in enumerate(scope) if mask >> j & 1)
                if outputs == {1}:
                    eq |= const
                while eq & (const - 1):
                    pivot = (eq & (const - 1)).bit_length() - 1
                    if pivot not in pivots:
                        pivots[pivot] = eq
                        break
                    eq ^= pivots[pivot]
                else:
                    assert not eq
    dimension = 0
    signatures = []
    offsets = []
    for site in range(formula.sites):
        if site not in pivots:
            signatures.append(1 << dimension)
            dimension += 1
            offsets.append(0)
            continue
        row = pivots[site]
        bit = int(bool(row & const))
        sig = 0
        for j in range(site):
            if row >> j & 1:
                sig ^= signatures[j]
                bit ^= offsets[j]
        signatures.append(sig)
        offsets.append(bit)
    return signatures, offsets, dimension


def mask_instance(data_count, mask_bits):
    f = Formula()
    width = 1 << mask_bits
    data = [[f.fresh() for _ in range(width)] for _ in range(data_count)]
    copies = [[] for _ in range(mask_bits)]
    for row in data:
        for step in range(1, width):
            prev = (step - 1) ^ ((step - 1) >> 1)
            now = step ^ (step >> 1)
            bit = (now ^ prev).bit_length() - 1
            site = f.fresh()
            copies[bit].append(site)
            f.relation((row[prev], site, row[now]), lambda a, b, c: a ^ b == c)
    for group in copies:
        for j, first in enumerate(group):
            f.relation((first, group[(j+1) % len(group)], group[(j+2) % len(group)]),
                       lambda a, b, c: a == b)
    for i, row in enumerate(data):
        f.add(row[0], -row[1], data[(i+1) % data_count][2])
        f.add(-row[2], data[(i+1) % data_count][3], copies[i % mask_bits][0])
    return f


def compare_words():
    f = mask_instance(5, 3)
    signatures, offsets, dim = table_chart(f)
    g = popular(set(signatures), Fraction(1, 2))
    assert dim == 8 and len(g) == 3
    coset = [reduced(s, g) for s in signatures]
    reps = sorted(set(coset) - {0})
    assert len(reps) == 5
    accepted = set()
    max_width = 0
    # Enumerate a basis of restricted evaluations without using the gate roles.
    rows = tuple(g.values())
    offsets_seen = set()
    for u in range(1 << dim):
        coords = tuple(parity(r & u) for r in rows)
        if coords in offsets_seen:
            continue
        offsets_seen.add(coords)
        branch = [b ^ parity((s ^ r) & u) for b, s, r in zip(offsets, signatures, coset)]
        for clause in f.clauses:
            signs = {(coset[abs(l)-1], branch[abs(l)-1] ^ int(l < 0)) for l in clause}
            if (0, 1) in signs or any((r, b ^ 1) in signs for r, b in signs):
                continue
            max_width = max(max_width, len({r for r, b in signs if r}))
        for z in range(1 << len(reps)):
            labels = {r: (z >> i & 1) for i, r in enumerate(reps)}
            labels[0] = 0
            word = sum((b ^ labels[r]) << i for i, (b, r) in enumerate(zip(branch, coset)))
            if passed(word, f.clauses):
                accepted.add(word)
    truth = set()
    for u in range(1 << dim):
        word = sum((b ^ parity(s & u)) << i for i, (b, s) in enumerate(zip(offsets, signatures)))
        if passed(word, f.clauses):
            truth.add(word)
    assert truth == accepted and truth and max_width == 2
    return f.sites, len(f.clauses), len(set(signatures)), len(g), len(reps), len(accepted)


def majority_image():
    source = [(1, -2, 3), (-1, 2, -3)]
    n = 3
    f = Formula()
    shares = [[f.fresh() for _ in range(3)] for i in range(n)]
    partners = {}
    for block in shares:
        for v in block:
            pair = (f.fresh(), f.fresh())
            partners[v] = pair
            f.relation((v, *pair), lambda a, b, c: a == b == c)
    occ = []
    majority_rows = []
    for row in source:
        signed = []
        for lit in row:
            out = f.fresh()
            occ.append((abs(lit)-1, out))
            start = len(f.clauses)
            for a, b in combinations(shares[abs(lit)-1], 2):
                f.add(-a, -b, out)
                f.add(a, b, -out)
            majority_rows.extend(f.clauses[start:])
            signed.append(out if lit > 0 else -out)
        f.add(*signed)
    assert len(set(f.clauses)) == len(f.clauses) == 19 * len(source) + 18 * n
    assert f.sites == 9*n + 3*len(source)
    true_words = []
    for share in range(1 << (3*n)):
        old = sum((sum(value(share, s) for s in group) >= 2) << i for i, group in enumerate(shares))
        perfect = share
        for v, pair in partners.items():
            for s in pair:
                perfect |= value(share, v) << (s-1)
        old_loss = sum(false_clause(old, c) for c in source)
        physical_old_rows = [tuple((out if lit > 0 else -out) for lit, (_,out) in zip(row, occ[3*j:]))
                             for j, row in enumerate(source)]
        best = len(f.clauses)
        for outputs in range(1 << len(occ)):
            candidate = perfect | sum((outputs >> j & 1) << (out-1) for j, (_, out) in enumerate(occ))
            raw = sum(false_clause(candidate,c) for c in majority_rows + physical_old_rows)
            best = min(best,raw)
        assert best == old_loss
        if old_loss:
            continue
        complete = perfect | sum((old >> i & 1) << (out-1) for i,out in occ)
        assert passed(complete,f.clauses)
        for v in range(1,3*n+1):
            assert not passed(complete ^ (1 << (v-1)),f.clauses)
        true_words.append((old, complete))
    all_bits = (1 << f.sites) - 1
    share_bits = (1 << (3*n)) - 1
    base = sum(1 << (3*i) for i in range(n))
    library = [pattern | extra for pattern in (base, base ^ share_bits) for extra in (0, all_bits ^ share_bits)]
    for old in range(1 << n):
        words = [w for o,w in true_words if o == old]
        if not words:
            continue
        flips = {sum(value(w, group[0]) << i for i,group in enumerate(shares)) for w in words}
        assert len(flips) == 1 << n
        assert 2 * min((w ^ e).bit_count() for w in words for e in library) <= f.sites - 2*n
    return f.sites, len(f.clauses), len(true_words), (1 << (3*n + len(occ)))


if __name__ == '__main__':
    print('Hidden-subspace bounds and translated even moments:', small_sets())
    print('Punctured signatures, exact and popular ranks, quotient size:', punctured())
    print('Physical sites, clauses, signatures, popular rank, quotient labels, true words:', compare_words())
    print('Majority sites, clauses, true words, optimized physical cases:', majority_image())


def folded_majority_chart():
    from folded_literal_advice import inner_signs, symbol

    q, k, inner_length, inner_dimension = 8, 2, 63, 6
    inner = [sum((sign < 0) << i for i, sign in enumerate(inner_signs(a))) for a in range(64)]
    probe_words = [sum(inner[symbol(message, x)] << (inner_length * x) for x in range(q))
                   for message in range(64)]
    bound = (q - k + 1) * ((inner_length + inner_dimension - 1) // inner_dimension)
    distances = [word.bit_count() for word in probe_words[1:]]
    assert probe_words[0] == 0 and min(distances) == max(distances) == 256 >= bound
    assert all(probe_words[a] ^ probe_words[b] == probe_words[a ^ b]
               for a in range(64) for b in range(64))

    formula = Formula()
    def copy(site):
        new, spare = formula.fresh(), formula.fresh()
        formula.relation((site, new, spare), lambda a, b, c: a == b == c)
        return new

    shares = [[formula.fresh() for _ in range(3)] for _ in range(3)]
    outputs = [formula.fresh() for _ in shares]
    for block, out in zip(shares, outputs):
        for a, b in combinations(block, 2):
            first, second = copy(a), copy(b)
            formula.add(-first, -second, out)
            formula.add(first, second, -out)
    formula.add(copy(outputs[0]), -copy(outputs[1]), copy(outputs[2]))

    # Compile the entire six-share binary generator with ordinary proper XOR rows.
    message_sites = shares[0] + shares[1]
    parity_sites = {1 << i: site for i, site in enumerate(message_sites)}
    for mask in range(1, 64):
        if mask not in parity_sites:
            low = mask & -mask
            out = formula.fresh()
            formula.relation((parity_sites[low], parity_sites[mask ^ low], out),
                             lambda a, b, c: a ^ b == c)
            parity_sites[mask] = out
    probes = []
    for i in range(q * inner_length):
        mask = sum(((probe_words[1 << j] >> i) & 1) << j for j in range(6))
        probes.append(copy(parity_sites[mask]))

    sig, offsets, dim = table_chart(formula)
    assert dim == 12 and not any(offsets)
    def row_key(literals):
        return tuple(sorted(literals, key=lambda l: (abs(l), l)))

    # A chart clause is constant true precisely when its falsifying equations conflict.
    def normalized_clause(clause):
        pivots = {}
        labels = []
        for lit in clause:
            i = abs(lit) - 1
            sign = offsets[i] ^ int(lit < 0)
            labels.append(-sig[i] if sign else sig[i])
            eq = (sig[i] << 1) | sign
            while eq > 1 and eq.bit_length() in pivots:
                eq ^= pivots[eq.bit_length()]
            if eq == 1:
                return None
            if eq:
                pivots[eq.bit_length()] = eq
        return row_key(set(labels))

    live = {row for clause in formula.clauses if (row := normalized_clause(clause)) is not None}
    labels = {abs(l) for row in live for l in row}
    recognized = {}
    defining = set()
    for out in labels:
        for block in combinations(sorted(labels - {out}), 3):
            rows = {row_key(row) for a, b in combinations(block, 2)
                    for row in [(-a, -b, out), (a, b, -out)]}
            if rows <= live:
                assert out not in recognized
                recognized[out] = block
                defining.update(rows)
    expected = {sig[o-1]: tuple(sorted(sig[s-1] for s in block)) for block, o in zip(shares, outputs)}
    assert recognized == expected
    old_row = row_key([sig[outputs[0]-1], -sig[outputs[1]-1], sig[outputs[2]-1]])
    assert live - defining == {old_row} and len(live) == 19

    counts = Counter()
    probe_changes = set()
    for word in range(1 << 9):
        votes = [sum(value(word, s) for s in block) >= 2 for block in shares]
        if not (votes[0] or not votes[1] or votes[2]):
            continue
        canonical = sum(int(vote) << (s - 1) for block, vote in zip(shares, votes) for s in block)
        if all(sum(value(word, s) for s in block) % 2 == vote for block, vote in zip(shares, votes)):
            assert canonical == word
            counts[tuple(votes)] += 1
        params = word | sum(int(vote) << (o - 1) for o, vote in zip(outputs, votes))
        observed = sum(parity(params & sig[site - 1]) << i for i, site in enumerate(probes))
        assert observed == probe_words[word & 63]
        probe_changes.add((observed ^ probe_words[canonical & 63]).bit_count())
    assert len(counts) == 7 and set(counts.values()) == {1} and probe_changes == {0, 256}
    return min(distances), bound, len(live), len(counts), max(probe_changes)


if __name__ == '__main__':
    print('Folded distance, lower bound, recognized live rows, vote words, changed probes:',
          folded_majority_chart())
