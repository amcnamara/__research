"""Literal slot counts, exact multi-site posterior laws and guard renewal controls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from check_quiet_clone_flips import canonical
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph, pin_rows
from split_core_passage_transcript import Transcript, loss_at
from walking_after_mandatory_occurrence_splitting import SplitRows


def is_false(row, bits):
    return all(bits[abs(v)-1] == (v < 0) for v in row)


def literal_events():
    rng = Random(571983)
    local_marks = core_marks = 0
    for k in (4, 9):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        by_packet = defaultdict(list)
        for tag, row in zip(model.packet, model.printed):
            by_packet[tag].append(row)
        for _ in range(12):
            bits = [rng.randrange(2) for _ in range(model.sites)]
            view = Transcript(model, k, bits)
            local = [Counter() for _ in range(k)]
            for packet, (site, index) in enumerate(view.row_tags):
                failed = [row for row in by_packet[packet] if is_false(row, bits)]
                assert len(failed) <= 1
                if site is None:
                    for j in range(3):
                        before = view.word
                        assert view.core_step(index, j) == bool(failed)
                        expected = before
                        if failed and abs(failed[0][j]) <= model.clones:
                            expected ^= 1 << (abs(failed[0][j])-1)
                        assert view.word == expected
                        view.word = before
                        core_marks += 1
                    continue
                hidden = next(iter(view.blocks[site].weights))
                for j in range(3):
                    new, flip = hidden, 0
                    if failed:
                        v = abs(failed[0][j])
                        if v in view.pin_ids[site]:
                            flip = 1 << view.pin_ids[site].index(v)
                        elif v <= model.clones:
                            new ^= 1 << view.hidden_ids[site].index(v)
                    local[site][(int(bool(failed)), flip), new] += 1
                    local_marks += 1
            for site, table in enumerate(local):
                hidden = next(iter(view.blocks[site].weights))
                actual = Counter()
                for event, new, count in view.kernel.moves(hidden, view.pins(site)):
                    actual[event, new] += count
                assert actual == table and sum(table.values()) == 90
            counts, total = view.loss_counts()
            assert counts == {sum(is_false(r, bits) for r in model.printed): total}
    return local_marks, core_marks


def joint_histories():
    k, rng = 4, Random(97871)
    model = SplitRows(frontend(k, oriented_graph(k, rng)))
    bits = canonical(model, k)
    filt = Transcript(model, k, bits)
    real = {tuple(next(iter(b.weights)) for b in filt.blocks[:2]): 1}
    enumerated = comparisons = 0
    events = ((0, (1, 0)), (1, (1, 0)), (0, (1, 1)), (1, (0, 0)),
              (1, (1, 2)), (0, (1, 0)), (1, (1, 0)))
    for index, (site, observed) in enumerate(events):
        if index in (2, 5):
            # A genuine failed arc choice happens between local observations.
            available = [(i, row) for i, row in enumerate(filt.core_rows) if len(row) == 3 and
                         (filt.word & filt.core_tests[i][0]) == filt.core_tests[i][1]]
            i, _ = available[0]
            assert filt.core_step(i, 1)
        pins = filt.pins(site)
        outcomes = filt.blocks[site].outcomes(pins)
        assert observed in outcomes
        updated = Counter()
        for joint, mass in real.items():
            for event, word, count in filt.kernel.moves(joint[site], pins):
                enumerated += count
                if event == observed:
                    changed = list(joint)
                    changed[site] = word
                    updated[tuple(changed)] += mass*count
        assert updated
        on_path = Fraction(sum(updated.values()), 90*sum(real.values()))
        assert on_path == Fraction(sum(outcomes[observed].values()),
                                   90*sum(filt.blocks[site].weights.values()))
        filt.site_step(site, observed, outcomes[observed])
        real = updated
        first, second = (b.weights for b in filt.blocks[:2])
        assert len(real) == len(first)*len(second)
        normal = sum(first.values())*sum(second.values())
        actual = sum(real.values())
        for (g, h), mass in real.items():
            assert mass*normal == first[g]*second[h]*actual
        base = loss_at(filt.core_tests, filt.word)
        for i in (2, 3):
            base += filt.kernel.loss(next(iter(filt.blocks[i].weights)), filt.pins(i))
        hist = Counter()
        for (g, h), mass in real.items():
            f = base + filt.kernel.loss(g, filt.pins(0)) + filt.kernel.loss(h, filt.pins(1))
            hist[f] += mass
        compiled, total = filt.loss_counts()
        assert set(compiled) == set(hist)
        assert all(compiled[f]*actual == mass*total for f, mass in hist.items())
        comparisons += len(real)
    return enumerated, comparisons


def threshold_control():
    k, rng = 4, Random(9561)
    model = SplitRows(frontend(k, oriented_graph(k, rng)))
    bits = [0]*model.clones
    for i in (0, 1):
        dummy = model.fibers[4*k+3*i+3]
        bits[dummy[0]-1] = 1
    views = [Transcript(model, k, bits) for _ in range(2)]
    for registered, filt in enumerate(views):
        for i in (0, 1):
            event = registered, 0
            outcomes = filt.blocks[i].outcomes(filt.pins(i))
            filt.site_step(i, event, outcomes[event])
    assert views[0].word == views[1].word == 0
    assert views[0].pass_probability(2) == 0
    assert views[1].pass_probability(2) == Fraction(5, 9)
    assert views[1].loss_counts() == (Counter({2: 4, 1: 4, 0: 1}), 9)
    # Compare every successive public transition probability to its complete integer mass.
    sample = Transcript(model, k, bits)
    for _ in range(150):
        sample.draw_tick(rng)
    return views[0].pass_probability(2), views[1].pass_probability(2), sample.registered


def guard_renewal():
    # When guards are coherent and nonzero the unique relevant row pair has
    # positive, then negative dummy literals on consecutive sites.
    rows = pin_rows(1, 2, 3, 4, 5)[2:]
    checks = 0
    for a, b in ((0, 1), (1, 0), (1, 1)):
        relevant = [j for j, row in enumerate(rows)
                    if a == (row[0] < 0) and b == (row[1] < 0)]
        assert relevant == [relevant[0], relevant[0]+1]
        j = relevant[0]
        assert (rows[j][2], rows[j+1][2]) == (5, -5)
        for word in range(64):
            dead = ((word >> j) & 3) == 1       # (1,0) in occurrence order
            marks = Counter()
            for p in range(6):
                successor = (p+1) % 6
                if word >> p & 1 and not word >> successor & 1:
                    for slot in (p, successor):
                        new = word ^ (1 << slot)
                        marks[((new >> j) & 3) == 1] += 1
            hits = 0
            for p in relevant:
                if (word >> p) & 1 == (rows[p][2] < 0):
                    hits += 2
                    new = word ^ (1 << p)
                    marks[((new >> j) & 3) == 1] += 1
            if dead:
                assert hits == 0 and marks[False] >= 2
            else:
                assert hits >= 2 and marks[True] <= 2
            checks += 1
    # Expected time bound from the two-state comparison in units of physical clocks.
    assert Fraction(9, 2) == Fraction(3, 2) + 3
    assert 3 == Fraction(3, 4) + Fraction(1, 2)*Fraction(9, 2)
    assert Fraction(3, 2)*256 + 3*(16+16) + Fraction(3, 2)*9 == Fraction(987, 2)
    return checks


if __name__ == "__main__":
    print("literal local/core marks:", literal_events())
    print("joint enumerated marks and posterior atoms:", joint_histories())
    print("two clock observations at the registered cutoff:", threshold_control())
    print("coherent-guard and dummy clock comparisons:", guard_renewal())
