"""Check diffuse four-tip words, signed matching multiplicities, and the actual compiler scores."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from random import Random
from types import SimpleNamespace

from diffuse_walsh_quartets_on_connected_triangle_rings import (
    TriangleRingWalsh, read_diffuse_count, sample_native_minimum,
)
from check_affine_xor_path_evidence import direct_loss
from check_recovering_signed_five_row_paths import canonical_rows
from dual_channel_decoding_for_an_affine_bank_of_ors import walsh
from indexing_minimizing_words_on_original_projective_prints import IndexedNativeMinimum, line_at
from programming_cuts_with_projective_point_pins import sidon_names
from projective_line_native_profiles import ProjectiveLines
from recovering_the_cut_graph_from_unpinned_projective_signs import NativeRecoveredCut
from removing_all_pins_from_a_projective_cut_source import ExteriorProjectivePrint
from sampling_signed_projective_line_quartets import complete_minimum_source_word


def ring_edges(h):
    edges = []
    for i in range(h):
        left, right = h + 2*i, h + 2*i + 1
        edges += [(i, left), (i, right), (left, right), (right, h + 2*((i + 1) % h))]
    return {tuple(sorted(edge)) for edge in edges}


class PrintedRing:
    """Original Sidon core in shuffled cluster coordinates, with its factor-32 zero-pin extension."""
    def __init__(self, h, seed):
        self.h = h
        self.q, self.length = 3*h, 8*h
        self.edges = ring_edges(h)
        self.names = sidon_names(self.q)
        self.half = (1 << max(self.names).bit_length()) * self.length
        rng = Random(seed)
        group_order = list(range(self.q))
        rng.shuffle(group_order)
        self.owners = {}
        groups = []
        for i in group_order:
            head = self.half + self.names[i] * self.length
            group = list(range(head, head + self.length))
            self.owners.update((point, (i, point - head)) for point in group)
            rng.shuffle(group)
            groups.append(group)
        index = {i: j for j, i in enumerate(group_order)}
        self.received_edges = [(index[i], index[j]) for i, j in self.edges]
        self.law = TriangleRingWalsh(groups, self.received_edges, self.pair_bit)
        self.tip_ids = [index[i] for i in range(h)]
        self.group_order = group_order

    def pair_bit(self, a, b):
        i, u = self.owners[a]
        j, v = self.owners[b]
        if i == j or tuple(sorted((i, j))) in self.edges:
            raise AssertionError("a quartet should only read its raw nonedge blocks")
        return (((i ^ j) & ((u ^ v) // 2)).bit_count() % 2)

    def reordered(self, rows):
        ordered = [0] * self.q
        for group, mask in zip(self.law.groups, rows):
            for index, point in enumerate(group):
                i, offset = self.owners[point]
                ordered[i] |= ((mask >> index) & 1) << offset
        return ordered

    def pair_score(self, ordered):
        coeff = [walsh([1 - 2 * ((row >> z) & 1) for z in range(self.length)]) for row in ordered]
        score = sum((f[0]**2 - self.length) // 2 for f in coeff)
        for i, j in combinations(range(self.q), 2):
            if (i, j) in self.edges:
                score -= coeff[i][0] * coeff[j][0]
            else:
                mode = 2 * (i ^ j)
                score += coeff[i][mode] * coeff[j][mode]
        return score, coeff

    def core_spins(self, ordered):
        width, length = 2 * self.half, self.length
        pairs = {self.names[i] ^ self.names[j]: (i, j) for i, j in combinations(range(self.q), 2)}
        values = [1] * width
        for point in range(1, self.half):
            pair = pairs.get(point // length)
            bit = int(pair in self.edges)
            if pair is not None and pair not in self.edges:
                bit = ((pair[0] ^ pair[1]) & ((point % length) // 2)).bit_count() % 2
            values[point] = 1 - 2 * bit
        label = {name: i for i, name in enumerate(self.names)}
        for offset in range(self.half):
            i = label.get(offset // length)
            bit = offset % 2 if i is None else (ordered[i] >> (offset % length)) & 1
            values[self.half + offset] = 1 - 2 * bit
        return values

    def canonical_scores(self, ordered, *, literal=False):
        values = self.core_spins(ordered)
        width, length = 2 * self.half, self.length
        core, rem = divmod(width**3 - sum(c**3 for c in walsh(values)), 12 * width)
        assert rem == 0
        if literal:
            # The XOR difference is insensitive to ordering within a genuine printed triple.
            negative = sum(1 << i for i, value in enumerate(values) if value < 0)
            shifted = negative
            failures = 0
            lower_half = {1 << j: ((1 << width) - 1) // ((1 << (1 << j)) + 1)
                          for j in range(width.bit_length() - 1)}
            for bit in range(1, width):
                # Maintain the vector v[x xor bit] by translating along the changed binary digits.
                change = bit ^ (bit - 1)
                while change:
                    shift = change & -change
                    low = lower_half[shift]
                    shifted = ((shifted & low) << shift) | ((shifted >> shift) & low)
                    change ^= shift
                mismatches = (shifted ^ negative).bit_count()
                failures += width - mismatches if values[bit] < 0 else mismatches
            assert failures == 6 * core
        outer = 32 * width
        price = core + self.q * length * (outer - width) // 4
        return core, price, outer

    def decoded_indexed(self, joined, decorated):
        width = 2 * self.half
        strong = self.core_spins([0] * self.q)
        # Pack once from ordinary Boolean digits, preserving the canonical point offset.
        packed = bytearray((width + 7) // 8)
        for i in range(1, width):
            if strong[i] < 0:
                packed[(i - 1) // 8] |= 1 << ((i - 1) % 8)
        base = int.from_bytes(packed, "little")
        weak = tuple(sorted(self.owners))
        rng = Random(5119)
        center = base ^ sum(rng.randrange(2) << (p - 1) for p in weak)
        def pair_sign(i, j):
            a, b = weak[i], weak[j]
            # Both received tips lie in the original unsigned core.
            return 1 - 2 * (((center >> (a-1)) ^ (center >> (b-1)) ^ (center >> ((a^b)-1))) & 1)
        def loss(word):
            rows = [0] * self.q
            diff = word ^ base
            while diff:
                flag = diff & -diff
                vertex, z = self.owners[flag.bit_length()]
                rows[vertex] |= 1 << z
                diff ^= flag
            return self.canonical_scores(rows)[1]
        def complete(word):
            def port(a):
                return (word >> (a - 1)) & 1
            def sign(a, b, c):
                if c < width or a >= width:
                    return 0
                if a not in self.owners:
                    return port(a)
                balance = next(d for d in range(1, width) if (d & a).bit_count() % 2 == 0)
                return (balance & b).bit_count() % 2
            return IndexedNativeMinimum(32 * width, sign, port, joined=joined, decorated=decorated)
        model = SimpleNamespace(weak=weak, center=center, pair_sign=pair_sign, loss=loss)
        graph = SimpleNamespace(model=model, groups=self.law.groups, edges=self.received_edges,
                                length=self.length, base=base, baseline=loss(base))
        return SimpleNamespace(graph=graph, complete=complete)


def all_matchings(values):
    if not values:
        yield ()
        return
    a, *rest = values
    for i, b in enumerate(rest):
        for tail in all_matchings(rest[:i] + rest[i+1:]):
            yield ((a, b),) + tail


def four_tip_ground():
    coefficients = [tuple(walsh([1 - 2*((bits >> z) & 1) for z in range(4)])) for bits in range(16)]
    ground = Counter()
    tested = 0
    for left in product((0, 1), repeat=4):
        right = [1 ^ left[(i + 1) % 4] for i in range(4)]
        domains = [range(16) if a != b else [15 * (1 ^ a)] for a, b in zip(left, right)]
        for rows in product(*domains):
            tested += 1
            if any(coefficients[rows[i]][i^j] != coefficients[rows[j]][i^j]
                   for i, j in combinations(range(4), 2)):
                continue
            diffuse = sum(max(map(abs, coefficients[mask])) < 4 for mask in rows)
            ground[diffuse] += 1
    assert ground == {0: 226, 4: 128}
    return tested, dict(ground)


def quartet_tables():
    fixture = PrintedRing(8, 1704)
    law = fixture.law
    planes = accepted = 0
    for four in combinations(range(8), 4):
        ids = tuple(fixture.tip_ids[i] for i in four)
        exists = four[0] ^ four[1] ^ four[2] ^ four[3] == 0
        assert law.is_plane(ids) == exists
        if not exists:
            continue
        planes += 1
        observed = set()
        for signs in range(64):
            filling = law.quartet(ids, signs)
            vectors = {}
            for i in ids:
                row = filling[i]
                vectors[i] = [Q(law.length - 2 * (row ^ law.factor(i, j)).bit_count(), law.length)
                              for j in sorted(ids) if j != i]
                assert all(abs(v) == Q(1, 2) for v in vectors[i])
                assert abs(law.length - 2 * row.bit_count()) * 2 == law.length
            for k, (i, j) in enumerate(combinations(sorted(ids), 2)):
                first = Q(law.length - 2 * (filling[i] ^ law.factor(i, j)).bit_count(), law.length)
                second = Q(law.length - 2 * (filling[j] ^ law.factor(j, i)).bit_count(), law.length)
                assert first == second == Q(1 - 2*((signs >> k) & 1), 2)
            observed.add(tuple(filling[i] for i in ids))
        assert len(observed) == 64
        accepted += len(observed)
    return planes, accepted


def bundle_counts():
    fixture = PrintedRing(8, 8403)
    law = fixture.law
    multiplicities = Counter()
    histogram = Counter()
    for matching in all_matchings(list(law.tips)):
        bundles = law.bundles(matching)
        histogram[len(bundles)] += 1
        for signs in range(16):
            for marks in range(1 << len(bundles)):
                changed = tuple(sorted(b for i, b in enumerate(bundles) if (marks >> i) & 1))
                occupied = {i for b in changed for i in b}
                keep = tuple(sorted((tuple(sorted(edge)), (signs >> i) & 1)
                                    for i, edge in enumerate(matching) if edge[0] not in occupied))
                multiplicities[keep, changed] += 1
    assert histogram == {0: 56, 2: 49}
    assert all(n <= 12**len(b) for (_, b), n in multiplicities.items())
    images = sum(64**len(b) for _, b in multiplicities)
    lower = 16 * sum(n * Q(19, 3)**k for k, n in histogram.items())
    assert images >= lower
    return dict(histogram), len(multiplicities), max(multiplicities.values()), images


def pure_count(h, monomers):
    return sum(factorial(h) * monomers**(h - 2*m) // (factorial(h - 2*m) * factorial(m))
               for m in range(h // 2 + 1))


def counting_bounds():
    checked = 0
    for dimension in range(3, 10):
        h = 1 << dimension
        factorial_moment = lambda k: Q(comb(h // 2, k), prod(h - 1 - 2*t for t in range(k)))
        lower = factorial_moment(2) - 3 * factorial_moment(3)
        assert lower == Q(h*(h-2)*(h-6), 16*(h-1)*(h-3)*(h-5)) >= Q(1, 24)
        pure = 2 * sum(comb(h, u) * pure_count(h-u, 2) for u in range(0, h+1, 2))
        assert pure <= 2 * pure_count(h, 3)
        total_paired = factorial(h) // factorial(h // 2)
        assert Q(pure_count(h, 3), total_paired) == sum(
            Q(factorial(h // 2) * 9**s, factorial(h // 2 - s) * factorial(2*s))
            for s in range(h // 2 + 1))
        checked += 1
    return checked


def original_words():
    outputs = []
    for h in (4, 8, 16):
        fixture = PrintedRing(h, 185 + h)
        law = fixture.law
        base = fixture.canonical_scores([0] * fixture.q)
        expected = base[1] - fixture.length**2 * (len(fixture.edges) - h)
        rng = Random(4019 + h)
        examples = touched = 0
        for i in range(18):
            old = law.uniform_old_cut(rng)
            assert sum(old[a] == old[b] for a, b in fixture.received_edges) == h
            rows, marked = law.sample(rng)
            ordered = fixture.reordered(rows)
            score, coefficients = fixture.pair_score(ordered)
            baseline = fixture.q * fixture.length*(fixture.length-1)//2 - len(fixture.edges)*fixture.length**2
            assert score - baseline == 2 * fixture.length**2 * (len(fixture.edges) - h)
            assert sum(max(map(abs, f)) < fixture.length for f in coefficients) == 4 * marked
            if i < 2:
                assert law.diffuse_count(rows) == 4 * marked
            if i < 2 or (marked and not examples):
                _, actual, outer = fixture.canonical_scores(ordered, literal=(i == 0 and h <= 8))
                assert actual == expected
                examples += int(bool(marked))
            touched += marked
        assert examples and touched
        outputs.append((h, outer, expected, 7 * expected, touched))
    return outputs


def thermal_rows():
    rng = Random(66167)
    results = Counter()
    for h in (4, 8, 16):
        fixture = PrintedRing(h, 6291 + h)
        law = fixture.law
        length, q = fixture.length, fixture.q
        allsites = range(q)
        for trial in range(42):
            tips = list(law.tips)
            rng.shuffle(tips)
            edges = list(zip(tips[::2], tips[1::2]))
            rows = law.matched_word(edges, rng.getrandbits(h // 2))
            if trial % 3:
                for four in law.bundles(edges):
                    rows_by_tip = law.quartet(four, rng.getrandbits(6))
                    for i, mask in rows_by_tip.items():
                        rows[i] = mask
            rows = fixture.reordered(rows)
            for _ in range(trial % 4):
                rows[rng.randrange(q)] ^= 1 << rng.randrange(length)
            score, coeff = fixture.pair_score(rows)
            optimum_score = (q * length * (length-1) // 2
                             + (len(fixture.edges) - 2*h) * length**2)
            gap = Q(optimum_score - score, 2 * length**2)
            mu = [Q(f[0], length) for f in coeff]
            excess = sum((1 + mu[i] * mu[j]) / 2 for i, j in fixture.edges) - h
            nonedge = [(i, j) for i, j in combinations(allsites, 2) if (i, j) not in fixture.edges]
            slack = [1 - a*a for a in mu]
            mismatch = 0
            for i, j in nonedge:
                a, b = [Q(coeff[k][2*(i^j)], length) for k in (i, j)]
                slack[i] -= a*a
                slack[j] -= b*b
                mismatch += (a-b)**2
            residue = sum(slack) + mismatch
            assert min(slack) >= 0 and gap == excess + residue/4
            assert sum((1 - abs(mu[i])) / 2 for i in range(h, q)) <= 2 * excess
            results["identity"] += 1
            if gap >= Q(1, 64):
                continue
            results["low"] += 1
            results["positive_low"] += gap > 0
            pure = {i: next((j for j, value in enumerate(f) if abs(value) == length), None)
                    for i, f in enumerate(coeff)}
            exceptional = {i for i in allsites if pure[i] is None}
            incoming = {i: [] for i in exceptional}
            for i in set(allsites) - exceptional:
                mode = pure[i]
                if not mode:
                    continue
                assert i < h and mode % 2 == 0
                target = i ^ (mode // 2)
                assert target in allsites and tuple(sorted((i, target))) not in fixture.edges
                if target in exceptional:
                    incoming[target].append(i)
                else:
                    assert pure[target] == mode and coeff[i][mode] == coeff[target][mode]
            assert all(len(v) <= 1 for v in incoming.values())
            error = 0
            for i in exceptional:
                neighbors = (exceptional - {i}) | set(incoming[i])
                modes = [0] + [2*(i^j) for j in neighbors if tuple(sorted((i, j))) not in fixture.edges]
                residual = 1 - sum(Q(coeff[i][m], length)**2 for m in modes)
                error += residual
                off = Q(1, 8 * (isqrt(length) + 1))
                # Perturb the true projection by a small constant coordinate, then round every copy.
                for offset in (off, -off):
                    rounded = sum(int(sum(Q(coeff[i][m], length) * (-1)**((z&m).bit_count() % 2)
                                          for m in modes) + offset < 0) << z for z in range(length))
                    j = (rounded ^ rows[i]).bit_count()
                    assert length * residual >= Q(15, 16) * j
                    results["rounded"] += 1
            assert error <= residue
    assert results["positive_low"] and results["rounded"]
    return dict(results)


def named_readout():
    geometry = ProjectiveLines(8)
    rng = Random(15461)
    groups = [tuple(range(128 + 4*i, 132 + 4*i)) for i in range(12)]
    law = TriangleRingWalsh(groups, ring_edges(4), None)
    weak = sum(1 << (p - 1) for g in groups for p in g)
    center = rng.getrandbits(geometry.points)
    base = center ^ (rng.getrandbits(geometry.points) & weak)
    model = SimpleNamespace(g=geometry, center=center, weak_mask=weak)
    graph = SimpleNamespace(model=model, base=base)
    literals = list(range(1, geometry.order))
    rng.shuffle(literals)
    literals = [p if rng.getrandbits(1) else -p for p in literals]
    reader = NativeRecoveredCut.__new__(NativeRecoveredCut)
    reader.port_literals = literals
    reader.graph = graph
    for phase in geometry.linear:
        rows = [rng.randrange(16) for group in groups]
        # In two variables the eight affine sign tables have even Hamming weight.
        expected = sum(row.bit_count() % 2 for row in rows)
        strong = (1 << rng.randrange(40)) | (1 << rng.randrange(60, 100))
        ports = law.port_word(base, rows) ^ phase ^ strong
        named = {abs(p): ((ports >> i) & 1) ^ (p < 0) for i, p in enumerate(literals)}
        assert read_diffuse_count(reader, law, named) == expected
    return len(geometry.linear)


def physical_blocks():
    checked = 0
    for joined in (False, True):
        geometry = ProjectiveLines(4 if joined else 2)
        for sign in (0, 1):
            target = geometry.stars[3] if sign else 0
            rows = geometry.raw_rows(target)
            for measured in range(8):
                desired = ((measured.bit_count() % 2) ^ sign) * (7 if joined else 1)
                candidates = (measured | (x << 3) for x in range(1 << (geometry.points - 3)))
                filling = min(candidates, key=lambda word: (geometry.syndrome(word) ^ target).bit_count())
                bits = {i: (filling >> (i-1)) & 1 for i in range(1, geometry.order)}
                for decorated in (False, True):
                    native = complete_minimum_source_word(rows, decorated, bits)
                    assert direct_loss(canonical_rows(rows, decorated), native) == desired
                    checked += len(rows) * (25 if decorated else 19)
    return checked


def named_words():
    ranks = total_sites = total_clauses = 0
    rng = Random(3926)
    for dimension in range(2, 9):
        g = ProjectiveLines(dimension)
        assert all(line_at(g.order, i) == line for i, line in enumerate(g.lines))
        ranks += len(g.lines)
    for order in (8, 16):
        original = ExteriorProjectivePrint(ProjectiveLines(2), {1: 1, 2: 0}, factor=order // 4)
        signs = dict(original.signed_lines())
        bits = rng.getrandbits(order - 1)
        port = lambda a: (bits >> (a-1)) & 1
        wrong = sum((port(a) ^ port(b) ^ port(c)) != target for (a, b, c), target in signs.items())
        for joined, decorated in product((False, True), repeat=2):
            rows = tuple(original.raw_rows(joined))
            indexed = IndexedNativeMinimum(order, lambda a, b, c: signs[a, b, c], port,
                                           joined=joined, decorated=decorated)
            sources = {i: indexed[i] for i in range(1, indexed.anchor)}
            literal = complete_minimum_source_word(rows, decorated, sources)
            assert len(literal) == indexed.variables
            assert all(indexed[i] == literal[i] for i in range(1, indexed.variables+1))
            assert direct_loss(canonical_rows(rows, decorated), indexed) == (7 if joined else 1) * wrong
            total_sites += indexed.variables
            total_clauses += indexed.clauses
    large = []
    for h in (4, 8):
        fixture = PrintedRing(h, 8811)
        for joined, decorated in product((False, True), repeat=2):
            decoded = fixture.decoded_indexed(joined, decorated)
            word, marked = sample_native_minimum(decoded, rng)
            addresses = [1, word.order-1, word.anchor, word.anchor+1, word.variables]
            addresses.extend(rng.randrange(1, word.variables+1) for i in range(70))
            assert all(word[i] in (0, 1) for i in addresses)
            large.append((h, joined, decorated, word.variables, word.clauses, marked))
    return ranks, total_sites, total_clauses, large


if __name__ == "__main__":
    print("complete four-tip truth tables and ground sectors", four_tip_ground(), flush=True)
    print("planes and all compatible signed four-site fillings", quartet_tables(), flush=True)
    print("perfect matchings by bundles, coarse outputs, maximum preimages and distinct words",
          bundle_counts(), flush=True)
    print("exact factorial and monomer controls", counting_bounds(), flush=True)
    print("original source sizes, full minimizing scores by geometry, sampled diffuse planes",
          original_words(), flush=True)
    print("thermal norm decomposition, low-energy and rounded projection checks", thermal_rows(), flush=True)
    print("signed named readouts with strong errors at every additive phase", named_readout(), flush=True)
    print("literal private clauses at all port words, signs, geometries and printers", physical_blocks(), flush=True)
    print("canonical line ranks, literal whole-word coordinates and clauses, indexed large complete words",
          named_words(), flush=True)
