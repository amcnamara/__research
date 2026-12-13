"""Independent exact covers, signed predecoded lifts and all first-trial masses.

The receiver gets the calibrated signed frame from carrier, with reversed
physical names, random local sign switches and unordered comparisons. This
does not reprint or reparse the native SAT clauses.
"""
from collections import Counter
from fractions import Fraction as F
from random import Random
from types import SimpleNamespace

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from linear_positive_triples_on_a_programmable_prism import (
    Split, linear_marker, sorted_row, valid,
)
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import (
    GuardedPair, exact_pair, replaced,
)
from receiving_colored_prism_joins_from_numbered_measurements import BundlePairs, ReceivedJoin


def two_taps(n, cnf, padding, inverted):
    """Use the same guard. Put the complement equation first for both taps."""
    a = linear_marker(n, cnf, padding, triads=True)
    b = a.source.old.marker
    rows = list(a.layers[0].rows)
    j = rows.index((a.source.complement[b], b, b+1))
    rows[0], rows[j] = rows[j], rows[0]
    first = Split(rows, inverted).program
    order = tuple(sorted_row(row, first.default, first.marker)
                  for part in first.parts() for row in part)
    return Split(order, inverted, by_color=True).program, a, rows, order


def covers(edges):
    """Direct Algorithm X on the service coordinates, without cycle equations."""
    n = len(edges)//3
    masks = [sum(1 << (i*n+t) for i, t in enumerate(e)) for e in edges]
    support = [[] for _ in range(3*n)]
    for i, e in enumerate(edges):
        for j, t in enumerate(e):
            support[n*j+t].append(i)

    def search(rest, picked):
        if not rest:
            yield tuple(sorted(picked))
            return
        pos = rest
        todo = None
        while pos:
            x = pos & -pos
            pos ^= x
            alive = [i for i in support[x.bit_length()-1] if masks[i] & rest == masks[i]]
            if not alive:
                return
            if todo is None or len(todo) > len(alive):
                todo = alive
                if len(todo) == 1:
                    break
        for i in todo:
            yield from search(rest ^ masks[i], picked+(i,))

    yield from search((1 << (3*n))-1, ())


def models(n, cnf, padding):
    return Counter(x for x in range(1 << (n+padding))
                   if all(any((x >> (abs(i)-1) & 1) ^ (i < 0) for i in row)
                          for row in cnf))


def compare(program, a, rows, order, rec, expected, ids=None):
    d = GuardedPair(rec)
    all_selections = list(covers(rec.triples))
    marked = list(d.selected())
    assert sorted(marked+[d.g.lift(d.g.default)]) == sorted(all_selections)
    old = a.source.old
    projected = Counter()
    sectors = Counter()
    for sel in all_selections:
        # Read the x port directly from every occurrence, without the solver's lift.
        indices = sel if ids is None else [ids[t] for t in sel]
        service = {order[i//3][i%3] for i in indices}
        rails = {}
        for j, row in enumerate(rows):
            for slot, x in enumerate(row):
                bit = 9*j+3*slot+1 in service
                assert rails.setdefault(x, bit) == bit
        for u, v in a.source.complement.items():
            assert rails[u] != rails[v]
        assignment = sum(1 << (i-1) for i in range(1, old.variables+1) if rails[i])
        assert valid(old, assignment)
        bit = (rec.marker in sel) ^ rec.inverted
        assert bit == rails[old.marker] and bit == (sel in marked)
        sectors[bit] += 1
        if bit:
            projected[assignment % (1 << (old.marker-1))] += 1
        else:
            assert assignment == a.initial
    assert sectors[0] == 1 and projected == expected
    assert program.inverted == rec.inverted
    return d, all_selections


def switch(mapping, obs, tap):
    rng = Random(63151)
    labels = [(len(mapping)+1-i)*rng.choice((-1, 1)) for i in mapping]
    # The raw pair retains the calibrated XOR gauge.
    for i in tap:
        labels[i-1] = abs(labels[i-1])
    rows = [((abs(labels[b-1]), abs(labels[a-1])),
             z ^ (labels[a-1] < 0) ^ (labels[b-1] < 0)) for (a, b), z in obs]
    rng.shuffle(rows)
    return labels, rows, tuple(abs(labels[i-1]) for i in reversed(tap))


def observed_check(reader, rec, obs, tap, raw, bit):
    count = len(reader.native.mapping)
    packed = raw.to_bytes((count+7)//8, 'little')
    named = bytearray(count+1)
    for i, x in enumerate(reader.native.mapping):
        named[abs(x)] = (packed[i//8] >> (i % 8) & 1) ^ (x < 0)
    assert all(named[x] ^ named[y] == b for (x, y), b in obs)
    assert named[tap[0]] ^ named[tap[1]] == bit
    # The carrier's bundles have consecutive slots and zero original spin gauges.
    spins = sum(((raw_part.bit_count() & 1) << j) for j, raw_part in enumerate(
        int.from_bytes(packed[(30*i)//8:(30*i+37)//8], 'little') >> ((30*i) % 8)
        & ((1 << 30)-1) for i in range(count//30)))
    assert rec.law.energy(spins) == rec.law.floor


def physical(cnf, inverted):
    p, a, rows, order = two_taps(2, cnf, 1, inverted)
    job, reader, obs, tap = carrier(p)
    reader.native.mapping, obs, tap = switch(reader.native.mapping, obs, tap)
    rec = ReceivedJoin(reader, {}, obs, tap)
    expected = models(2, cnf, 1)
    d, all_selections = compare(p, a, rows, order, rec, expected)
    assert len(expected) in (0, 4)
    # Each linked bundle pair has one free 30-vector of prescribed parity.
    # Each single has 29 independent bits except the tapped single with 15.
    n = rec.law.N
    links = (len(obs)-14)//30
    assert 2*links < n and 30*links+14 == len(obs)
    exponent = 29*links + 29*(n-2*links-1) + 15
    assert rec.fiber.logical_count == 1 << (n-links)
    assert rec.fiber.lift_count == 1 << exponent
    unit = 2**(9*p.m) * 3**(job.spare+3)
    table = (1, len(expected))
    counts = table[::-1] if inverted else table
    assert rec.floor_counts(counts) == tuple((unit*z) << exponent for z in table)
    rng = Random(52381)
    for sel in all_selections:
        raw = rec.lift(sel, rng)
        observed_check(reader, rec, obs, tap, raw, (rec.marker in sel) ^ inverted)
    assert abs(d.short_coin().probability()-F(len(expected), 1+len(expected))) < F(1, 4)
    print('Signed carrier', inverted, n, len(obs), len(rec.triples), table,
          'log2 lift count', exponent, 'whole words', len(all_selections), flush=True)


def small():
    for cnf in (((1, 1), (2, -2)), ((1, 1), (-1,)), ((1, 2), (-1, 2))):
        for inverted in (False, True):
            p, a, rows, order = two_taps(2, cnf, 1, inverted)
            idx = list(range(p.m))
            Random(175).shuffle(idx)
            triples = tuple((i//3, (p.successor[i]-p.m)//3,
                             (p.successor[p.successor[i]]-2*p.m)//3) for i in idx)
            rec = SimpleNamespace(triples=triples, marker=idx.index(1-inverted),
                                  inverted=inverted)
            _, selections = compare(p, a, rows, order, rec, models(2, cnf, 1), idx)
            print('Scrambled table', inverted, len(triples), len(selections))


def heat(choices, sign):
    """Every seed, gap and orientation in a six-spin BundlePairs control.

    Two copies of the unique default, two of each distinct marked solution.
    The constructed energy is a test of exact_pair, not a prism Hamiltonian.
    """
    n = 6
    frame = SimpleNamespace(nodes=range(n), sites=30*n, fixed_word=0, gauge=[0]*n,
                            bundle_sites=[range(30*i, 30*i+30) for i in range(n)])
    native = SimpleNamespace(sites=range(30*n), mapping=range(1, 30*n+1))
    obs = [((31+i, 61+i), int(i == 0)) for i in range(30)]
    obs.extend(((i+1, i+2), sign if i == 0 else 0) for i in range(0, 28, 2))
    fiber = BundlePairs(native, frame, obs, (29, 30))
    assert fiber.lift_count == 1 << (29*5-14)
    assert fiber.logical_count == 32
    seen = Counter()
    gaps = {}
    sides = {}
    law = SimpleNamespace(q=F(1, 32), floor=0, energy=gaps.__getitem__)
    rec = SimpleNamespace(unit=2, law=law, fiber=fiber)
    total = Counter()
    for w in range(64):
        if (w >> 1 ^ w >> 2) & 1 == 0:
            continue
        side = sign ^ (w & 1)
        sides[w] = side
        k = seen[side]
        seen[side] += 1
        gap = 0 if k < 2*(choices if side else 1) else 1+(k+side) % 3
        gaps[w] = gap
        total[side] += law.q**gap
    assert [sum(sides[w] == b and not d for w, d in gaps.items())
            for b in range(2)] == [2, 2*choices]

    class Retry(Exception):
        pass

    class Tape:
        def __init__(self, script):
            self.path = iter(script)

        def randrange(self, m):
            step = next(self.path, None)
            if step is None:
                assert m == 3
                raise Retry
            size, output = step
            assert m == size and 0 <= output < size
            return output

        def getrandbits(self, k):
            return self.randrange(1 << k)

    trial = Counter()

    def check(script, mass, pair=None):
        tape = Tape(script)
        try:
            result = exact_pair(lambda t: replaced(range(choices), t), rec, tape)
        except Retry:
            result = None
        assert next(tape.path, None) is None and result == pair
        trial[pair] += mass

    def accepted(script, mass, bit):
        for first in (0, 1):
            check(script+[(2, first)], mass/2, (first, first ^ bit))

    # The D:B arm weights are 2:1. Group equiprobable histories by first hit.
    no = [(j+1, j) for j in range(1, choices+1)]
    for j in range(choices+1):
        hit = no[:j]+[(j+2, 0)] if j < choices else no
        weight = F(1, (j+1)*(j+2)) if j < choices else F(1, choices+1)
        for draw in (0, 1):
            accepted([(3, draw)]+hit, weight/3, int(j < choices))
        if j < choices:
            check([(3, 2)]+hit, weight/3)
    preimages = Counter()
    for seed in range(64):
        x = fiber.uniform_logical(SimpleNamespace(getrandbits=lambda _: seed))
        preimages[x] += 1
        script = [(3, 2)]+no+[(64, seed)]
        weight = F(1, 3*(choices+1)*64)
        if not gaps[x]:
            check(script, weight)
            continue
        den = 32**(gaps[x]-1)
        accepted(script+[(den, 0)], weight/den, sides[x])
        if den > 1:
            check(script+[(den, 1)], weight*(den-1)/den)
    assert preimages == Counter({w: 2 for w in gaps})
    assert sum(trial.values()) == 1
    assert trial[None] < F(1, 2)
    for a in (0, 1):
        for b in (0, 1):
            assert trial[a, b]/(1-trial[None]) == total[a ^ b]/(2*sum(total.values()))
    if choices:
        # Dropping the extra default test leaves the hot atoms too heavy.
        wrong = [(choices+1)*total[b]-choices*2*(choices if b else 1) for b in (0, 1)]
        assert wrong[1]/sum(wrong) != total[1]/sum(total.values())
    print('All logical seeds', choices, sign, 'retry', trial[None],
          'XOR one', total[1]/sum(total.values()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    small()
    for count in (0, 1, 4):
        for offset in (0, 1):
            heat(count, offset)
    for formula in (((1, 1), (2, -2)), ((1, 1), (-1,))):
        for polarity in (False, True):
            physical(formula, polarity)
