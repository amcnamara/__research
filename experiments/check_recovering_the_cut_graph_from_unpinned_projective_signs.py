"""Literal four-line votes, frame-blind graph recovery and nonworsening complete native lifts."""

from itertools import combinations, product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_decoding_mutually_dependent_projective_ports import join_signed_blocks
from check_recovering_signed_five_row_paths import canonical_rows, scramble
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from programming_cuts_with_projective_point_pins import PinnedCut, sidon_names
from projective_line_native_profiles import ProjectiveLines
from recovering_the_cut_graph_from_unpinned_projective_signs import (
    NativeRecoveredCut, RecoveredCutGraph, line_votes, voted_weak_model,
)
from removing_all_pins_from_a_projective_cut_source import ExteriorProjectivePrint


def literal_votes():
    rng = Random(10922)
    comparisons = 0
    for s in (3, 4, 5):
        g = ProjectiveLines(s)
        for _ in range(6):
            signs = rng.getrandbits(len(g.lines))
            raw = [signs >> j & 1 for j in range(len(g.lines))]
            expected = [0] * g.order
            repaired = 0
            for j, target in enumerate(g.lines):
                counts = []
                for a, b, c in (target, target[1:] + target[:1], target[::-1]):
                    n = sum(raw[j] ^ raw[g.line_index(a, v)] ^ raw[g.line_index(b, a ^ v)]
                            ^ raw[g.line_index(c, v)] for v in range(1, g.order) if v not in target)
                    counts.append(n)
                    comparisons += g.order - 4
                assert len(set(counts)) == 1
                for a in target:
                    expected[a] += counts[0]
                repaired |= (raw[j] ^ (2 * counts[0] > g.order - 4)) << j
            assert line_votes(g, signs) == (expected, repaired)
            frame = g.syndrome(rng.getrandbits(g.points))
            assert line_votes(g, signs ^ frame) == (expected, repaired ^ frame)
    return comparisons


def restriction_rank():
    rng = Random(221)
    tested = 0
    for s in range(3, 8):
        g = ProjectiveLines(s)
        for _ in range(80):
            holes = set(rng.sample(range(1, g.order), rng.randrange(g.order // 4)))
            pivots = {}
            for line in g.lines:
                if not holes.isdisjoint(line):
                    continue
                row = sum(1 << (a - 1) for a in line)
                while row and row.bit_length() in pivots:
                    row ^= pivots[row.bit_length()]
                if row:
                    pivots[row.bit_length()] = row
            assert len(pivots) == g.points - len(holes) - s
            tested += 1
    return tested


def renamed_signs(g, source, rng):
    n = g.order
    dim = n.bit_length() - 1
    # Rotation followed by an invertible triangular binary operation.
    def permute(a):
        rotated = ((a << 2) | (a >> (dim - 2))) & (n - 1)
        return rotated ^ ((rotated << 1) & (n - 1))
    names = [permute(a) for a in range(n)]
    assert len(set(names)) == n
    data = bytearray((len(g.lines) + 7) // 8)
    for (a, b, _), sign in source.signed_lines():
        if sign:
            j = g.line_index(names[a], names[b])
            data[j // 8] |= 1 << (j % 8)
    frame = rng.getrandbits(g.points)
    return int.from_bytes(data, "little") ^ g.syndrome(frame), names


def original_graphs():
    rng = Random(8735)
    results = []
    tested = strict = 0
    shapes = ([[], [(0, 1)]], [[], [(0, 1), (1, 2)], [(0, 1), (1, 2), (0, 2)]])
    for q, graphs in zip((2, 3), shapes):
        cut = PinnedCut(q, graphs[0])
        g = ProjectiveLines((32 * cut.geometry.order).bit_length() - 1)
        for edges in graphs:
            cut = PinnedCut(q, edges)
            source = ExteriorProjectivePrint(cut.geometry, cut.pins)
            signs, names = renamed_signs(g, source, rng)
            found = RecoveredCutGraph(g, signs)
            assert set(found.model.weak) == {names[a] for a in source.balance}
            assert len(found.groups) == q and found.length == cut.length
            assert len(found.edges) == len(edges)
            if q > 2:
                lookup = {frozenset(names[a] for a in group): i for i, group in enumerate(cut.groups)}
                old = [lookup[frozenset(group)] for group in found.groups]
                assert {tuple(sorted((old[i], old[j]))) for i, j in found.edges} == cut.edges
            assert found.baseline == source.constant + cut.baseline_loss
            for bits in product((0, 1), repeat=q):
                word = found.point_word(bits)
                assert found.model.loss(word) == found.baseline - cut.length**2 * found.cut_size(bits)
                assert found.cut_size(found.round_points(word)) >= found.cut_size(bits)
            answer, exact = found.solve()
            optimum = max(cut.cut_size(bits) for bits in product((0, 1), repeat=q))
            assert exact and found.cut_size(answer) == optimum
            for trial in range(60):
                phase = rng.choice(g.linear)
                if trial < 40:
                    word = found.base ^ (rng.getrandbits(g.points) & found.model.weak_mask) ^ phase
                    if trial % 2:
                        word ^= 1 << rng.randrange(g.points)
                else:
                    word = rng.getrandbits(g.points)
                actual = found.model.loss(word)
                rounded = found.model.loss(found.point_word(found.round_points(word)))
                assert rounded <= actual
                strict += rounded < actual
                tested += 1
            results.append((q, len(edges), g.points, len(g.lines), found.model.loss(found.point_word(answer))))
    return results, tested, strict


def complete_graph_control(q, repeated=False):
    rng = Random(61 + q)
    g = ProjectiveLines(9)
    groups = [tuple(g.order // 2 + 2 * v + t for t in (0, 1)) for v in sidon_names(q)]
    owner = {a: i for i, group in enumerate(groups) for a in group}
    d = g.order // 2 - 1
    def sign(a, b):
        i, j = sorted((owner[a], owner[b]))
        if i == j:
            return 1
        if repeated and i == 0 and j in (1, 2):
            return 1 if a % 2 == b % 2 else -1
        return -1
    errors = {g.line_index(a, b) for a, b in combinations(owner, 2) if sign(a, b) < 0}
    for a in owner:
        # For zero spin field this singleton count is independent of all pair signs.
        count = (d - len(owner) + 1) // 2
        singly = [g.line_index(a, b) for b in range(1, g.order)
                  if b < (a ^ b) and b not in owner and (a ^ b) not in owner]
        errors.update(rng.sample(singly, count))
    signs = sum(1 << j for j in errors) ^ g.syndrome(rng.getrandbits(g.points))
    if repeated:
        assert set(voted_weak_model(g, signs).weak) == set(owner)
        try:
            RecoveredCutGraph(g, signs)
        except ValueError as error:
            assert "no certified cut representation" in str(error)
            return q, "repeated nonedge frequency rejected"
        raise AssertionError("incompatible frequencies were accepted")
    found = RecoveredCutGraph(g, signs)
    assert {frozenset(x) for x in found.groups} == set(map(frozenset, groups))
    assert len(found.edges) == q * (q - 1) // 2
    bits, exact = found.solve()
    assert exact == (q == 5)
    assert found.cut_size(bits) >= (q * (q - 1) + 3) // 4
    if exact:
        assert found.cut_size(bits) == q**2 // 4
    return q, len(found.edges), found.cut_size(bits), exact


def physical_words():
    rng = Random(1132)
    g = ProjectiveLines(6)
    source = ExteriorProjectivePrint(ProjectiveLines(2), {3: 1}, 16)
    signs = source.point_stars[0] ^ g.syndrome(rng.getrandbits(g.points))
    evaluations = 0
    witnesses = []
    for joined in (False, True):
        rows = join_signed_blocks(g, signs, rng) if joined else g.raw_rows(signs)
        for decorated in (False, True):
            if joined and decorated:
                # Preserve the named decorated source and stream its entire microscopic print.
                native = NativeRecoveredCut.joined(ProjectivePortSource(rows, True))
                row_count = 25 * len(rows)
                def score(word):
                    return direct_loss(canonical_rows(rows, True), word)
            else:
                printed, _ = scramble(rows, decorated, rng)
                native = NativeRecoveredCut.from_printed(printed, joined=joined)
                row_count = len(printed)
                def score(word):
                    return direct_loss(printed, word)
            bits, exact = native.graph.solve()
            assert exact and native.graph.cut_size(bits) == 1
            word = native.lift(bits)
            target = (7 if joined else 1) * 30
            assert score(word) == target
            assert native.graph.cut_size(native.read_cut(word)) == 1
            for literal in native.port_literals[::5]:
                word[abs(literal)] ^= 1
            read = native.read_cut(word)
            old_loss = score(word)
            new_loss = score(native.lift(read))
            assert new_loss <= old_loss
            witnesses.append((row_count, len(word), target, old_loss, new_loss))
            evaluations += 3 * row_count
    return witnesses, evaluations


if __name__ == "__main__":
    print("literal ordered vote identities and strong restriction ranks", literal_votes(), restriction_rank(), flush=True)
    print("hidden original graphs, nonworsening words, strict repairs", original_graphs(), flush=True)
    print("nonplanar recovered controls and failed orthogonality",
          [complete_graph_control(q) for q in (5, 8)], complete_graph_control(5, True), flush=True)
    print("native rows, variables, optimum, perturbed and repaired losses, total evaluations", physical_words(), flush=True)
