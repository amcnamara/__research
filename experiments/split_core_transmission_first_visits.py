"""Integer enclosures of emission counts before an isolated clone fiber empties."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from active_core_sets_on_the_split_expander import q_factor
from anchored_independent_center_trap import zero_gauge
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def fiber_kernel(width, outgoing, pin):
    """Unit rates for the two ends of each 10 edge and for unconditional deletions."""
    transitions = []
    for word in range(1 << width):
        counts = Counter()
        for j in range(width):
            neighbor = (j+1) % width
            if word >> j & 1 and not word >> neighbor & 1:
                counts[word ^ (1 << j)] += 1
                counts[word ^ (1 << neighbor)] += 1
        for j in outgoing + pin:
            if word >> j & 1:
                counts[word ^ (1 << j)] += 1
        transitions.append(counts)
    return transitions


def bounds(transitions, rewards, first_only, steps):
    """Uniformize at rate 16, enclosing either total events or one first event."""
    size = len(transitions)
    lower = [0] * size
    upper = [int(x != 0) if first_only else 2*x.bit_count() for x in range(size)]
    holding = [16-sum(row.values())-(reward if first_only else 0)
               for row, reward in zip(transitions, rewards)]
    assert min(holding) >= 0
    scale = 1
    for _ in range(steps):
        def advance(values):
            return [scale*r + h*values[x] + sum(n*values[y] for y, n in row.items())
                    for x, (row, r, h) in enumerate(zip(transitions, rewards, holding))]
        lower, upper = advance(lower), advance(upper)
        scale *= 16
    return [(F(lo, scale), F(hi, scale)) for lo, hi in zip(lower, upper)]


def emission_checks():
    cases = ((6, (4, 5), (), range(4)), (7, (1, 2), (0,), range(3, 7)))
    for width, outgoing, pin, incoming in cases:
        rows = fiber_kernel(width, outgoing, pin)
        signals = [[2*((x >> j) & 1) for x in range(1 << width)] for j in outgoing]
        total = bounds(rows, [a+b for a, b in zip(*signals)], False, 1024)
        visit = [bounds(rows, s, True, 512) for s in signals]
        for j in incoming:
            x = 1 << j
            lo, hi = total[x]
            first_lo = sum(v[x][0] for v in visit)
            first_hi = sum(v[x][1] for v in visit)
            if width == 6:
                assert lo <= 2 <= hi and hi == 2
                assert first_hi < F(13,25)
            else:
                assert F(3,4) < lo <= hi < F(5,6)
                assert first_hi < F(1,4)
            print(f"Length {width}, incoming slot {j}, total [{float(lo):.6f},"
                  f"{float(hi):.6f}], distinct [{float(first_lo):.6f},"
                  f"{float(first_hi):.6f}]")
    assert F(13, 25)*F(1, 4) == F(13, 100)


def actual_work_factors():
    # All Q first cores full, all second cores and all other sites zero.
    increase = q_factor(5, 0)/q_factor(6, 0)
    assert increase == F(7,6) and (increase+2)/3 == F(19,18)
    # Canonical zero, each Q core at count three.
    up = q_factor(2, 3)/q_factor(3, 3)
    down = q_factor(4, 3)/q_factor(3, 3)
    assert (up, down) == (F(16,15), F(14,15))
    assert up*down == F(224,225) and up+down == 2
    k = 4
    model = SplitRows(frontend(k, oriented_graph(k, Random(44873))))
    full_q = [0]*model.sites
    for q in range(k, 2*k):
        for clone in model.fibers[2*q+1]:
            full_q[clone-1] = 1
    gauge = zero_gauge(model.printed)[0]
    gauged_zero = [gauge[j+1] for j in range(model.sites)]
    assert sum(failed(r, full_q) for r in model.printed) == 2*k
    for initial, ratio in ((full_q, increase), (gauged_zero, up)):
        for q in range(k, 2*k):
            x, y = model.fibers[2*q+1], model.fibers[2*q+2]
            last = x[-1]
            def local(word):
                return q_factor(sum(word[i-1] for i in x), sum(word[i-1] for i in y))
            assert any(-last in row and failed(row, initial)
                       for row in model.effective[:model.work_count])
            word = initial.copy()
            word[last-1] ^= 1
            assert local(word)/local(initial) == ratio
            repair = (-x[-2], last)
            assert repair in model.effective and failed(repair, word)
            assert sum(failed(r, word) for r in model.printed if r[:2] == repair) == 1
            word[last-1] ^= 1
            assert word == initial


def repeated_link_upper(width, outlet, needed, inputs, steps=3072):
    """Bound hitting the child's first outlet with all repeated arrivals at its inlet."""
    states = [(word, run) for word in range(1 << width)
              for run in range(needed) if word or run]
    index = {state: i for i, state in enumerate(states)}
    neutral = fiber_kernel(width, (), ())
    # The final two indices are the empty absorbing state and the success boundary.
    empty, reached = len(states), len(states)+1
    rows = []
    for i, (word, run) in enumerate(states):
        moves = Counter({(y, run): weight for y, weight in neutral[word].items()})
        if run:
            moves[word, run-1] += 1
            moves[word, run+1] += 1
        elif word >> outlet & 1:
            moves[word ^ (1 << outlet), 0] += 1
            moves[word, 1] += 2
        holding = 16-sum(moves.values())
        assert holding >= 0
        terms = [(i, holding)]
        for state, weight in moves.items():
            j = reached if state[1] == needed else index.get(state, empty)
            terms.append((j, weight))
        rows.append(terms)
    scale = 1 << 32
    upper = [scale]*len(rows) + [0, scale]
    for _ in range(steps):
        upper = [(sum(weight*upper[j] for j, weight in terms) + 15)//16
                 for terms in rows] + [0, scale]
    return [F(upper[index[1 << j, 0]], scale) for j in inputs], len(rows)


def two_level_checks():
    count = 0
    for label, width, inputs, outlets, lengths in (
            ("P", 7, range(3,7), (1,2), (5,3)),
            ("Q", 6, range(4), (4,5), (6,4))):
        for core in range(2):
            bounds_by_child = []
            for j, length in zip(outlets, lengths):
                values, states = repeated_link_upper(width, j, length-core, inputs)
                bounds_by_child.append(values)
                count += states
            upper = max(2*(a+b) for a,b in zip(*bounds_by_child))
            assert upper < F(7,10)
            print(f"Root {label}, core {core}, two-level distinct upper {float(upper):.7f}")
    return count


if __name__ == "__main__":
    emission_checks()
    actual_work_factors()
    print("Transient link states over the eight enclosures:", two_level_checks())
