"""Literal collision scores, expander controls and exact minimum-repair embeddings."""

from collections import Counter
from itertools import combinations, product
from random import Random

from boolean_gates_in_four_lift_matchings import clean_module_groups
from check_matching_errors_in_four_lift_quartets import native_scores
from matching_errors_in_four_lift_quartets import ReceivedFourLift
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from sampler_local_views import mgg_edges


def clean_cut_controls():
    total = 0
    rng = Random(63485)
    for q in (5, 7, 13, 17, 21, 31):
        module = [list(range(j*q, (j+1)*q)) for j in range(3)]
        triples = [sum(1 << i for i in key) for key, _ in clean_module_groups(module)]
        n = 3*q
        if q == 5:
            words = range(1, (1 << n)-1)
        else:
            words = [1 << i for i in range(n)]
            words += [rng.randrange(1, 1 << min(n, 20)) for _ in range(10)]
            words += [rng.getrandbits(n) or 1 for _ in range(100)]
        least = len(triples)
        for word in words:
            mixed = sum(bool(v & word) and (v & word) != v for v in triples)
            assert mixed >= q-1
            least = min(least, mixed)
            total += 1
        assert least == q-1
    return total


def link_controls():
    cuts = votes = coexist = 0
    for side in (1, 2, 3, 4):
        n = side*side
        raw = mgg_edges(side)
        used = [set() for _ in range(n)]
        simple = set()
        for i, j, color in colored_links(side):
            assert i < j and color < 15 and color not in used[i] and color not in used[j]
            used[i].add(color)
            used[j].add(color)
            simple.add((i, j))
        assert simple == {tuple(sorted(e)) for e in raw}
        for mask in range(1 << n):
            small = min(mask.bit_count(), n-mask.bit_count())
            boundary = sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in raw)
            assert 5*boundary >= 2*small
            cuts += 1
        if n > 9:
            continue
        # Symbols 0 and 1 are consistent modules. Symbol 2 marks a mixed module.
        for marks in product(range(3), repeat=n):
            if any({marks[i], marks[j]} == {0, 1} for i, j in simple):
                continue
            damaged = marks.count(2)
            minority = min(marks.count(0), marks.count(1))
            majority = max(marks.count(0), marks.count(1))
            signed = [1 if v == 1 else -1 if v == 0 else 0 for v in marks]
            energy = sum((signed[i]-signed[j])**2 for i, j in raw)
            variance_times_n = n*(minority+majority) - (majority-minority)**2
            assert 2*minority*n <= variance_times_n
            assert 12*variance_times_n <= 13*n*energy
            assert energy <= 8*damaged and 3*minority <= 13*damaged
            coexist += minority > 0
            votes += 1
    assert coexist
    return cuts, votes, coexist


def independent_literal_score(lift, word):
    # Literal signs, row true counts, conflicts across and inside the printed groups.
    sites = Counter()
    group_counts = Counter()
    ordinary = 0
    for i, row in enumerate(lift.signed_rows()):
        count = sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
        ordinary += count == 0
        if count % 2 == 0:
            group_counts[i//4] += 1
            sites.update(abs(v) for v in row)
    j = sum(n-1 for n in group_counts.values())
    internal = sum(n*(n-1)//2 for n in group_counts.values())
    full = sum(n*(n-1)//2 for n in sites.values())
    return ordinary, (j, internal, full)


def check_base(lift):
    pairs = set()
    degree = Counter()
    for key, rhs in lift.base:
        assert len(set(key)) == 3 and not (rhs & ~0x69)
        for edge in combinations(sorted(key), 2):
            assert edge not in pairs
            pairs.add(edge)
        degree.update(key)
    assert max(degree.values()) <= 2*(lift.hub_side-1)
    assert len(degree) == lift.fibers
    assert sum(map(len, lift.hubs.values())) <= 12*len(lift.gates)
    assert len(lift.gates) <= 5*len(lift.clauses)


def damaged_words(lift, pilot, rng):
    yield 0
    yield (1 << (2*lift.fibers))-1
    yield pilot
    for k in (1, 2, 4, 9, 31):
        for _ in range(3):
            yield pilot ^ sum(1 << i for i in rng.sample(range(2*lift.fibers), k))
    ref = lift.hubs[0]
    for ids in ([ref[0]], list(ref)[::2], list(ref)[:len(ref)//2+1], list(ref)):
        cells = {i for m in ids for side in lift.modules[m] for i in side}
        yield pilot ^ sum(1 << (2*i+1) for i in cells)
    for _ in range(5):
        yield rng.getrandbits(2*lift.fibers)


def original_and_repair():
    rng = Random(524997)
    unsat = [tuple(v * (-1 if p & (1 << i) else 1) for i, v in enumerate((1, 2, 3)))
             for p in range(8)]
    tests = [
        ([(-1, -2, -3)], 31),
        ([(1, 2, -3), (-1, 2, 3)], 13),
        (unsat, 17),
        (unsat, 31),
        (unsat, 7),
    ]
    results = []
    for source, q in tests:
        lift = RobustMatchingLift(source, q)
        check_base(lift)
        losses = []
        for x in range(8):
            inputs = {i: (x >> (i-1)) & 1 for i in (1, 2, 3)}
            f = sum(not any(inputs[abs(v)] ^ (v < 0) for v in row) for row in source)
            losses.append(f)
            word = lift.encode(inputs, x % 2)
            assert lift.defects(word, True) == (2*f, 3*f, 3*f)
            assert lift.old_loss(lift.round_wires(word)) == f
            if not f:
                assert lift.raw_witness(lift.clause_values(inputs), x % 2) == word
        if len(source) == 8:
            assert set(losses) == {1}
        else:
            assert min(losses) == 0
        worst = max(range(8), key=losses.__getitem__)
        seed = lift.encode({i: (worst >> (i-1)) & 1 for i in (1, 2, 3)})
        trials = informative = 0
        for word in damaged_words(lift, seed, rng):
            f = lift.old_loss(lift.round_wires(word))
            deletions, inside, _ = lift.defects(word)
            assert 9*f <= 8*deletions
            if q >= 13:
                assert 2*f <= deletions
            if q >= 17:
                assert 3*f <= inside
            informative += f > 0 and deletions > 2*f
            trials += 1
        assert informative
        literal = independent_literal_score(lift, seed)
        assert literal[1] == lift.defects(seed, True)
        results.append((q, len(source), 4*len(lift.base), min(losses), trials, informative))
    return results


def printed_control():
    lift = RobustMatchingLift([(-1, -2, -3)], 31)
    word = lift.encode({1: 0, 2: 1, 3: 1})
    rows = tuple(lift.signed_rows(word))
    received = ReceivedFourLift(rows)
    total = 0
    for raw in (0, word):
        named = {v: (raw >> (v-1)) & 1 for v in received.names}
        for decorated in (False, True):
            count, loss = native_scores(received, named, decorated)
            assert loss == 0
            total += count
    assert lift.defects(word, True) == (0, 0, 0)
    return len(rows), total


if __name__ == "__main__":
    print("Clean-module cuts:", clean_cut_controls(), flush=True)
    print("Expander cuts, consistent damaged labellings, two live values:", link_controls(), flush=True)
    print("Hub side, old rows, new rows, optimum, damaged trials, nonminimal repairs:",
          original_and_repair(), flush=True)
    print("Original positive rows and four zero-loss native evaluations:", printed_control())
