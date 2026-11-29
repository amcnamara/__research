"""Recover the four matching witnesses from printed clauses and verify their clock events."""

from collections import defaultdict, deque
from fractions import Fraction as F
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED
from check_split_expander_inlet_histories import topology
from paired_core_counts_in_the_split_walk import PairedCoreTopology


def clock_book(model):
    book = {}
    for j, row in enumerate(model.effective):
        for mark, lit in enumerate(row):
            role = "work" if j < model.work_count else "birth" if lit > 0 else "death"
            assert (abs(lit), role) not in book
            book[abs(lit), role] = j, mark
    assert len(book) == 3 * model.clones
    return book


def witnesses(graph, model):
    by_scope = {tuple(row): j for j, row in enumerate(model.effective[:model.work_count])}
    for site, arcs in enumerate(graph.outgoing):
        w = graph.width[site]
        for pos, dest, h in arcs:
            lane, j = divmod(pos, w)
            plus = (w, j) == (7, 1)
            if lane != (0 if plus else 1):
                continue
            a = graph.names[site][pos]
            b = graph.names[dest][h]
            c = graph.names[dest][graph.width[dest] + h]
            assert (-a, b, c) in by_scope
            prior_a = graph.names[site][lane * w + (j - 1) % w]
            prior_b = graph.names[dest][(h - 1) % graph.width[dest]]
            yield (w, j), plus, (a, b, c, prior_a, prior_b)


def canonical(model, k, rng):
    bits = [rng.randrange(2) for _ in range(model.sites)]
    for old, fiber in model.fibers.items():
        role = 0 if old <= 2*k else 1 if old <= 4*k else 2 + (old - 4*k - 1) % 3
        for v, bit in zip(fiber, EXPECTED[role]):
            bits[v - 1] = int(bit)
    return bits


def event_marks(book, local, kind):
    a, b, c, pa, pb = local
    if kind == "positive":
        suppressed = [(v, role) for v in (pa, pb, a) for role in ("death", "work")]
        suppressed += [(b, "death"), (c, "birth"), (c, "work")]
        requested = [(a, "birth"), (b, "birth"), (b, "work")]
    elif kind == "donor":
        suppressed = [(a, "birth")] + [(v, role) for v in (b, c) for role in ("birth", "work")]
        requested = [(a, "work")]
    elif kind == "head":
        suppressed = [(a, "death"), (a, "work"), (c, "birth"), (c, "work"), (b, "death")]
        requested = [(b, "work")]
    elif kind == "negative":
        suppressed = []
        requested = [(b, "work"), (a, "death"), (a, "work"), (pb, "birth"), (pb, "work"), (b, "birth")]
    else:
        raise ValueError("unknown clock certificate")
    clocks = tuple(book[v] for v in suppressed + requested)
    assert len(set(clocks)) == len(clocks)
    return frozenset(clocks[:len(suppressed)]), clocks[len(suppressed):]


def verify_event(model, book, local, initial, kind):
    blocked, requests = event_marks(book, local, kind)
    position = {v: i for i, v in enumerate(local)}
    events = []
    for v in local:
        for role in ("birth", "death", "work"):
            clock = book[v, role]
            if clock in blocked:
                continue
            row = model.effective[clock[0]]
            inside = [(position[abs(z)], z < 0) for z in row if abs(z) in position]
            support = sum(1 << i for i, _ in inside)
            corner = sum(1 << i for i, negative in inside if negative)
            events.append((clock, support, corner, len(inside) < len(row), 1 << position[v]))
    start = sum(initial[v - 1] << i for i, v in enumerate(local))
    seen = {(start, 0)}
    todo = deque(seen)
    transitions = 0
    while todo:
        bits, flags = todo.popleft()
        if kind == "positive" and (flags & 3 == 3 or flags & 4):
            assert bits & 3 == 3
        elif kind == "donor" and flags:
            assert not bits & 1
        elif kind == "head" and flags:
            assert bits & 2
        elif kind == "negative" and bits & 3 == 2:
            # A work head precedes a neutral donor death, or a donor death,
            # a birth opportunity at the head predecessor and a neutral head birth all occur.
            assert flags & 2 or flags & 28 == 28
        for clock, support, corner, outside, bit in events:
            updated = flags
            if clock in requests:
                r = requests.index(clock)
                if kind == "positive":
                    updated |= (1, 2, 4 * bool(flags & 1))[r]
                elif kind == "negative":
                    updated |= (1, 4 | (2 * bool(flags & 1)), 4, 8, 8, 16)[r]
                else:
                    updated = 1
            violates = bits & support == corner
            states = [bits ^ bit] if violates else []
            if outside or not violates:
                states.append(bits)
            for after in states:
                transitions += 1
                nxt = after, updated
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
    return len(seen), transitions


def literal_checks():
    rng = Random(81965)
    labels = derivatives = histories = transitions = native_rows = 0
    templates = set()
    for k in (4, 7, 16):
        model, _, _ = topology(k, 342 + k)
        graph = PairedCoreTopology(model, k)
        book = clock_book(model)
        bits = canonical(model, k, rng)
        original = model.projected(bits)
        assert original == model.physical_choices(bits) and original[0] == 27 * k
        marks_by_type = defaultdict(set)
        sizes = defaultdict(int)
        for key, plus, local in witnesses(graph, model):
            a, b, c, pa, pb = local
            assert (bits[a-1], bits[b-1], bits[c-1], bits[pb-1]) == (
                (0, 0, 0, 1) if plus else (1, 0, 0, 0))
            if plus:
                assert bits[pa - 1] == 1
            d = int(key != (6, 4))
            assert (original[1][a], original[1][b]) == ((1, 1) if plus else (1 + d, 1))
            second = 0
            for first, other in ((a, b), (b, a)):
                bits[first - 1] ^= 1
                one = model.physical_choices(bits)
                assert one == model.projected(bits)
                bits[first - 1] ^= 1
                second += original[1][first] * one[1][other]
                native_rows += len(model.printed)
            assert second == (3 if plus else d)
            derivatives += 1
            all_marks = set()
            for kind in (("positive",) if plus else ("donor", "head", "negative")):
                suppressed, requests = event_marks(book, local, kind)
                all_marks.update(suppressed)
                all_marks.update(requests)
                if (key, kind) not in templates:
                    templates.add((key, kind))
                    s, t = verify_event(model, book, local, bits, kind)
                    histories += s
                    transitions += t
            assert marks_by_type[key].isdisjoint(all_marks)
            marks_by_type[key].update(all_marks)
            sizes[key] += 1
            labels += len(all_marks)
        assert len(sizes) == 4 and set(sizes.values()) == {k}
    return labels, derivatives, histories, transitions, native_rows


def margins():
    limits = []
    for name, low, high in (("clock", F(1, 96), F(1, 96)), ("step", F(1, 336), F(1, 312))):
        plus = (1 - 9 * high) * ((low - low**2 / 2)**2 + (1 - low)**2 * low**2 / 2)
        single = (1 - 5 * high) * (low - low**2 / 2)
        initial = F(30, 2**30)
        edits = F(30, 2**28)
        assert high + high**2 / 2 + initial < F(33, 32) * high
        assert F(33, 32) * high + edits < F(21, 20) * high
        assert plus - initial > F(23, 20) * high**2
        assert (F(21, 20) * high)**2 + edits < F(23, 20) * high**2
        assert single - initial > F(7, 8) * high > F(17, 20) * high + edits
        assert high**2 / 2 + 4 * high**3 + initial < F(5, 8) * high**2
        assert (F(17, 20) * high)**2 - edits > F(5, 8) * high**2
        limits.append((name, plus, single, high**2 / 2 + 4 * high**3))
    assert F(2752, 100 * 112) < F(1, 4) < F(2648, 100 * 104)
    return limits


if __name__ == "__main__":
    print("distinct marked clocks, pair derivatives, local automaton states, transitions and printed rows",
          literal_checks(), flush=True)
    print("clock and registered-step exact event bounds", margins(), flush=True)
