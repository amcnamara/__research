"""Native minimum at fixed active sites and the work factors in the actual split walk."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from anchored_independent_center_trap import zero_gauge
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph, pin_rows
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def drops(values):
    return sum(a > b for a, b in zip(values, values[1:] + values[:1]))


def minimum_word(k, arcs, model, active_p, active_q):
    """Return a word in the original clone gauge; all private pads may be zero."""
    outgoing = {q: {v for u, v in arcs if u == q} for q in active_q}
    word = [0] * model.sites
    for vertex in active_p | active_q:
        fiber = model.fibers[2*vertex + 1]
        if vertex < k:
            chosen = fiber[3:7]
        elif outgoing[vertex] <= active_p:
            chosen = fiber
        else:
            chosen = fiber[:1]
        for clone in chosen:
            word[clone - 1] = 1
    return word, len(active_p) + sum(not neighbors <= active_p
                                     for neighbors in outgoing.values())


def geometry_checks(rng):
    counts = literal_rows = 0
    for k in (4, 8, 24):
        arcs = oriented_graph(k, rng)
        model = SplitRows(frontend(k, arcs))
        left, right = range(k), range(k, 2*k)
        masks = range(1 << (2*k)) if k == 4 else [rng.getrandbits(2*k) for _ in range(45)]
        for mask in masks:
            a = {i for i in left if mask >> i & 1}
            b = {i for i in right if mask >> i & 1}
            word, target = minimum_word(k, arcs, model, a, b)
            assert target >= max(len(a), len(b))
            support = {i for i in range(2*k) if any(word[v-1]
                       for core in (2*i+1, 2*i+2) for v in model.fibers[core])}
            assert support == a | b
            assert not any(failed(row, word) for row in model.effective[:16*k])
            assert sum(failed(row, word) for row in model.printed) == target
            for i in range(model.clones, model.sites):
                word[i] = rng.getrandbits(1)
            assert sum(failed(row, word) for row in model.printed) == target
            counts += 1
            literal_rows += 2*len(model.printed)
    return counts, literal_rows


def local_lower_bounds():
    pchecks = qchecks = 0
    for local in product(range(2), repeat=5):
        assert sum(failed(row, local) for row in pin_rows(1, 2, 3, 4, 5)) >= any(local[:2])
        pchecks += 1
    for local in product(range(2), repeat=12):
        x, y = local[:6], local[6:]
        for empty in product(range(2), repeat=2):
            # On occupied receivers, set all incoming pairs true to minimize outgoing loss.
            charge = drops(x) + drops(y)
            charge += sum(empty[j] * (x[4+j]+y[4+j]) for j in range(2))
            assert charge >= int(any(local) and any(empty))
            qchecks += 1
    return pchecks, qchecks


EXPECTED = ["1010000", "010011", "00101011", "00100101", "010101"]


def gauge_checks(rng):
    count = 0
    for k in (1, 4, 7, 16, 33):
        arcs = ([(0, 1)]*2 + [(1, 0)]*2) if k == 1 else oriented_graph(k, rng)
        model = SplitRows(frontend(k, arcs))
        gauge, printed, _, _ = zero_gauge(model.printed)
        clones = [gauge[v+1] for v in range(model.clones)]
        for old, fiber in model.fibers.items():
            role = 0 if old <= 2*k else 1 if old <= 4*k else 2 + (old-4*k-1) % 3
            assert "".join(str(gauge[v]) for v in fiber) == EXPECTED[role]
            count += 1
        classes = Counter()
        for i, row in enumerate(model.effective):
            if failed(row, clones):
                classes["pin" if i < 8*k else "arc" if i < 16*k else "descent"] += 1
        assert classes == {"pin": 4*k, "arc": 6*k, "descent": 17*k}
        assert sum(all(v > 0 for v in row) for row in printed) == 27*k
    return count


def q_factor(x, y):
    return F(1, 2) + F((6-x)*(6-y), 72)


def martingale_checks():
    neutral = work = 0
    for word in product(range(2), repeat=12):
        fibers = word[:6], word[6:]
        s = tuple(map(sum, fibers))
        before = q_factor(*s)
        for side, fiber in enumerate(fibers):
            other = s[1-side]
            for j in range(6):
                if fiber[j] > fiber[(j+1) % 6]:
                    assert q_factor(s[side]-1, other) + q_factor(s[side]+1, other) == 2*before
                    neutral += 1
                after = q_factor(s[side] + 1-2*fiber[j], other)
                ratio = after / before
                assert F(6, 7) <= ratio <= F(7, 6)
                assert after / ratio == before
                work += 1
    assert q_factor(3, 3) == F(5, 8)
    assert F(5, 8)**16 * 2**8 * F(7, 6) * F(17, 16)**16 < F(19, 20)**16
    return neutral, work


if __name__ == "__main__":
    rng = Random(979331)
    print("Constrained words and literal row scores:", *geometry_checks(rng))
    print("Coherent pin and partial receiver cases:", *local_lower_bounds())
    print("Gauge fibers:", gauge_checks(rng))
    print("Neutral and work factors:", *martingale_checks())
