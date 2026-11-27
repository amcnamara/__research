"""Exact median relations, Tanner tags and affine-chart controls on finite words."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def xor_all(words):
    value = 0
    for word in words:
        value ^= word
    return value


def rank(words):
    pivots = {}
    for v in words:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def median(a, b, c):
    return (a & b) | (a & c) | (b & c)


def domain_control():
    count = translated = rectangles = 0
    for mask in range(1, 256):
        original = [i for i in range(8) if mask >> i & 1]
        if any(median(a, b, c) not in original for a, b, c in combinations(original, 3)):
            continue
        count += 1
        for base in original:
            rows = sorted(v ^ base for v in original)
            units = {v: 1 << j for j, v in enumerate(rows)}
            generators = {0}
            for i in range(3):
                containing = [v for v in rows if v >> i & 1]
                if containing:
                    common = 7
                    for v in containing:
                        common &= v
                    generators.add(common)
            assert generators <= set(rows)
            relations = []
            for a, b in combinations(rows, 2):
                corner = {a, b, a & b, a | b}
                if len(corner) == 4 and corner <= set(rows):
                    assert xor_all(v | 8 for v in corner) == 0
                    relations.append(xor_all(units[v] for v in corner))
            affine_rank = rank(v | 8 for v in rows)
            assert len(generators) == affine_rank
            assert rank(relations) == len(rows) - affine_rank
            assert rank(relations + [units[v] for v in generators]) == len(rows)
            translated += 1
            rectangles += len(relations)
    return count, translated, rectangles


def false_at(clause, word):
    return all((word >> (abs(lit) - 1) & 1) == (lit < 0) for lit in clause)


def forbidden(sites, bits):
    return tuple(-(i+1) if b else i+1 for i, b in zip(sites, bits))


def distinct_corners(sites, predicate):
    return [forbidden(sites, row) for row in product(range(2), repeat=3) if not predicate(*row)]


def extract(word, sites):
    return sum(((word >> i) & 1) << j for j, i in enumerate(sites))


def tanner_control():
    stars = [tuple(3*i+j for j in range(3)) for i in range(3)]
    stars += [tuple(3*i+j for i in range(3)) for j in range(3)]
    rows = [c for star in stars for c in distinct_corners(star, lambda a, b, c: a ^ b ^ c == 0)]
    bad = [sum(extract(x, star).bit_count() % 2 for star in stars) for x in range(512)]
    assert all(sum(false_at(c, x) for c in rows) == bad[x] for x in range(512))
    assert len(set(rows)) == len(rows) == 24
    assert all(x.bit_count() <= 2 * bad[x] or x.bit_count() >= 4 for x in range(512))
    assert all(bad[x ^ y] <= bad[x] + bad[y] for x in range(512) for y in range(512))
    honest = [x for x in range(512) if bad[x] == 0]
    assert len(honest) == 16 and min(x.bit_count() for x in honest if x) == 4
    assert {extract(x, (0, 1, 3, 4)) for x in honest} == set(range(16))
    for x in honest:
        for i in range(9):
            noisy = x ^ (1 << i)
            assert [y for y in honest if (noisy ^ y).bit_count() <= 1] == [x]
    # A proper three-bit old input has precisely one satisfying vote and two honest extensions.
    old_sites = (0, 1, 3)
    old_rows = distinct_corners(old_sites, lambda a, b, c: a + 2*b + 4*c == 5)
    for vote in range(8):
        completions = [x for x in range(512) if extract(x, old_sites) == vote]
        assert sum(not bad[x] for x in completions) == 2
        assert min(bad[x] + sum(false_at(c, x) for c in old_rows) for x in completions) == int(vote != 5)
    return honest, bad, old_sites, old_rows


class Tags:
    def __init__(self, honest):
        neighborhoods = [set((i + j) % 9 for j in range(-3, 4)) for i in range(9)]
        edges = [(i, j) for i, j in combinations(range(9), 2) if j in neighborhoods[i]]
        self.banks = [tuple(sorted(s)) for s in neighborhoods]
        self.banks.extend(tuple(sorted(neighborhoods[i] | neighborhoods[j])) for i, j in edges)
        self.starts = []
        self.width = 0
        self.lookups = []
        for sites in self.banks:
            self.starts.append(self.width)
            self.width += 1 << len(sites)
            self.lookups.append({extract(c, sites): c for c in honest})
        assert len(self.banks) == 36 and all(len(row) == 16 for row in self.lookups)

    def encode(self, word):
        return sum(1 << (start + extract(word, sites)) for start, sites in zip(self.starts, self.banks))

    def decode(self, received):
        # Each clean bank recovers the full subset since its local patterns have unique extensions.
        votes = Counter()
        for start, sites, lookup in zip(self.starts, self.banks, self.lookups):
            bank = (received >> start) & ((1 << (1 << len(sites))) - 1)
            labels = []
            while bank:
                unit = bank & -bank
                pattern = unit.bit_length() - 1
                if pattern not in lookup or len(labels) >= 4:
                    break
                labels.append(lookup[pattern])
                bank ^= unit
            if not bank:
                votes[tuple(sorted(labels))] += 1
        winner = [subset for subset, copies in votes.items() if 2 * copies > len(self.banks)]
        return winner[0] if winner else ()


def interval_control(honest, tags):
    encoded = [tags.encode(c) for c in honest]
    seen = set()
    tested = 0
    for size in range(9):
        for subset in combinations(encoded, size):
            signature = xor_all(subset)
            assert signature.bit_count() == size * len(tags.banks)
            if size <= 4:
                seen.add(signature)
            tested += int(size != 0)
    assert len(seen) == 2517 and tested == 39202
    # Radius 17 is below half the 36-bit minimum between distinct up-to-four subsets.
    damage = sum(1 << start for start in tags.starts[:17])
    for size in range(5):
        for subset in combinations(honest, size):
            assert tags.decode(xor_all(tags.encode(c) for c in subset) ^ damage) == subset
    # The sharp four-point example interpolates four honest tags by a single affine map.
    values = encoded[:4]
    sites = [0, 1, 2, 4]
    assert all(median(a,b,c) in sites for a, b, c in combinations(sites, 3))
    linear = [v ^ values[0] for v in values[1:]]
    assert [values[0] ^ xor_all(v for i, v in enumerate(linear) if x >> i & 1) for x in sites] == values
    return tested, len(seen)


def chart_and_bypass(honest, bad, old_sites, old_rows, tags):
    # Generators of the full two-bit cube omit 11. Its label is recovered from a rectangle.
    words = [next(c for c in honest if extract(c, old_sites) == v) for v in (0, 1, 2, 5)]
    def physical(c):
        return c | (tags.encode(c) << 9)
    noisy = [physical(c) ^ (1 << (9 + tags.starts[i])) for i, c in enumerate(words)]
    offset = xor_all(noisy)
    generator_candidates = set()
    for v in noisy[:3]:
        for h in (0, offset):
            generator_candidates.add((v ^ h) & 511)
    assert not any(not bad[c] and not any(false_at(row, c) for row in old_rows)
                   for c in generator_candidates)
    rectangle = tags.decode(offset >> 9)
    assert set(rectangle) == set(words)
    found = [c for c in set(rectangle) | generator_candidates
             if not bad[c] and not any(false_at(row, c) for row in old_rows)]
    assert found == [words[3]]
    default = physical(0)
    def two_maps(c, tag):
        return c | (tag << 9) if not bad[c] and tag == tags.encode(c) else default
    reached = set()
    for c in range(512):
        reached.add(two_maps(c, tags.encode(c)))
        assert two_maps(c, tags.encode(c) ^ 1) == default
    assert reached == {physical(c) for c in honest}
    assert any(false_at(row, 0) for row in old_rows)
    return found[0], len(reached)


def agnostic_affine_rows():
    degree = 64
    full = (1 << degree) - 1
    linear = tuple(sum(((u & v).bit_count() % 2) << v for v in range(degree)) for u in range(degree))
    inner = sorted(set(linear) | {v ^ full for v in linear})
    assert len(inner) == 128 and min(v.bit_count() for v in inner if v) == 32

    @lru_cache(None)
    def nearest(row):
        return min(inner, key=lambda codeword: ((row ^ codeword).bit_count(), codeword))

    def transpose(rows):
        return tuple(sum(((row >> j) & 1) << i for i, row in enumerate(rows)) for j in range(degree))

    def flip(word, cells):
        result = list(word)
        for i, j in cells:
            result[i] ^= 1 << j
        return tuple(result)

    def distance(a, b):
        return sum((x ^ y).bit_count() for x, y in zip(a, b))

    def old_loss(word):
        # One proper clause on three systematic row-zero edge bits, all zero in the bilinear word.
        return int(not (word[0] & 7))

    patterns = [[], [(0, 0)], [(0, 0), (0, 1)], [(i, i) for i in range(4)],
                [(i, j) for i in range(4) for j in range(4)],
                [(i, j) for i in range(8) for j in range(32)]]
    pilots = [[], [(i, (17*i + 5) % degree) for i in range(degree)],
              [(0, j) for j in range(degree)],
              [(i, j) for i in range(2) for j in range(32)],
              [(i, j) for i in range(4) for j in range(16)]]
    counts, increases = [], 0
    for perturbation in patterns:
        target = flip(linear, perturbation)
        target_rows = (target, transpose(target))
        bad = [sum(row not in inner for row in rows) for rows in target_rows]
        b = sum(bad)
        if len(perturbation) == 256:
            # Every nonzero product word has at least 32 nonzero columns of weight at least 32.
            # The bilinear word is therefore the unique nearest honest word, at distance 256 > rho L.
            assert bad == [0, 32] and distance(target, linear) == 256 < 32 * 32 // 2
        maximum = 0
        for pilot in pilots:
            start = flip(target, pilot)
            errors = distance(start, target)
            assert errors <= 64  # rho L / 2 for delta=1/2 and L=4096
            state = start
            previous_wrong = None
            for step in range(12):
                side = step % 2
                corrected = tuple(nearest(row) for row in state)
                wrong = sum(a != actual for a, actual in zip(corrected, target_rows[side]))
                if previous_wrong is None:
                    assert wrong <= bad[side] + errors // 16
                elif previous_wrong <= 8:
                    assert 4 * wrong <= 4 * bad[side] + previous_wrong
                state = transpose(corrected)
                previous_wrong = wrong
            # Twelve transposes restore row-major coordinates.
            if distance(state, start) > 128:
                state = start
            delta = distance(state, target)
            assert delta <= 2 * degree * b
            if not b:
                assert state == linear
            elif perturbation == [(0, 0)]:
                assert bad == [1, 1] and state == linear and delta == 1
                assert old_loss(target) == 0 and old_loss(state) == 1 <= b
                increases += 1
            maximum = max(maximum, delta)
        counts.append((len(perturbation), b, maximum))
    return counts, len(patterns) * len(pilots), increases


if __name__ == "__main__":
    print("Median-closed domains, translations, rectangles checked", domain_control())
    code, failures, coordinates, original = tanner_control()
    local_tags = Tags(code)
    print("Tag banks, tag bits, up-to-eight nonempty XORs, robust up-to-four decodings",
          len(local_tags.banks), local_tags.width, *interval_control(code, local_tags))
    print("Recovered old witness extension and number reached by two maps",
          *chart_and_bypass(code, failures, coordinates, original, local_tags))
    print("Agnostic (hidden flips, bad checks, max output distance), pilots and paid loss increases",
          *agnostic_affine_rows())
