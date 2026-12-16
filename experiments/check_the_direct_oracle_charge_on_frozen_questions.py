"""Direct-bit obstruction with indirect answers held fixed.

Enumerate paired adaptive two-query procedures, checking every actual table
and every budget until termination. The Z operation is implemented by finite
enumeration here. The single-key checks use a finite row of the prescribed
shape, with both possible choices for the first bit.
"""

from collections import Counter
from itertools import product


def queried(program, x):
    i, lo, hi, leaves = program
    first = (x >> i) & 1
    second = (x >> (hi if first else lo)) & 1
    return (leaves >> (2 * first + second)) & 1


def accepting(program):
    """Name collisions within one trial must receive the same bit."""
    i, lo, hi, leaves = program
    for first, second in product(range(2), repeat=2):
        if not (leaves >> (2 * first + second)) & 1:
            continue
        j = hi if first else lo
        if i == j and first != second:
            continue
        yield (1 << i) | (1 << j), (first << i) | (second << j)


def packed(truth, x):
    assert not (truth >> x) & 1
    best = [0] * 8
    for block in range(1, 8):
        if (truth >> (x ^ block)) & 1:
            for previous in range(8):
                if not block & previous:
                    union = previous | block
                    best[union] = max(best[union], 1 + best[previous])
    return max(best)


def trace(truth, calls, actual):
    known = disjoint = steps = 0
    while True:
        # The abstract Z step sees only the actual bits previously acquired.
        known_values = known & actual
        for mask, values in calls:
            if not ((values ^ known_values) & mask & known):
                break
        else:
            return False, steps
        known |= mask
        changed = mask & (values ^ actual)
        if not changed:
            return True, steps
        assert not disjoint & changed
        assert (truth >> (actual ^ changed)) & 1
        disjoint |= changed
        steps += 1


def small():
    bank = list(product(range(3), range(3), range(3), range(16)))
    truth = [sum(queried(p, x) << x for x in range(8)) for p in bank]
    cases = [tuple(accepting(p)) for p in bank]
    assert any(len(c) < p[3].bit_count() for c, p in zip(cases, bank))
    pack = {(t, x): packed(t, x) for t in range(256) for x in range(8) if not (t >> x) & 1}
    counts, budget_tests, no_tight = Counter(), 0, 0
    for i, j in product(range(len(bank)), repeat=2):
        table = truth[i] | truth[j]
        calls = cases[i] + cases[j]
        for x in range(8):
            found, failed = trace(table, calls, x)
            assert found == bool((table >> x) & 1)
            counts[found, failed] += 1
            for cap in range(4):
                # At cap+1 failures the predictor says YES even on a true NO.
                output = found or failed > cap
                if not found:
                    bound = pack[table, x]
                    assert failed <= bound
                    if output:
                        assert cap < bound
                        no_tight += cap + 1 == bound
                else:
                    assert output
                budget_tests += 1
    print("two-query branch pairs", len(bank) ** 2, "truth cases", sum(counts.values()))
    print("budget checks", budget_tests, "tight rejection errors", no_tight)
    print("truth and failures", sorted(counts.items()))


def keys(n):
    # A legal key is a 3*n-bit string. View a row as a set of positive names.
    top = 1 << (3*n - 1)
    for key in (17, top + 23):
        opposite = (1 - int(key >= top)) * top
        unknown = range(opposite, opposite + top)
        def yes(names):
            return any(w in unknown for w in names)

        assert not yes({key})
        # With a fixed legal key, NO has a singleton certificate inside
        # the single-hit promise. Switching any ONE opposite address also
        # gives acceptance, but the switched table has two hits.
        assert all(yes({key, w}) and len({key, w}) == 2 for w in unknown)
        assert all(yes({w}) != yes({key}) for w in unknown)
        # The positive version really has a path, even if acquired late.
        assert yes({unknown[-1]})

        def rounds(shared, first_error_only):
            known = {}
            steps = 0
            candidates = unknown[:-1] if shared else unknown
            for w in candidates:
                names = (w, unknown[-1]) if shared else (w,)
                if any(known.get(j) == 0 for j in names):
                    continue
                for j in names:
                    known[j] = int(key == j)
                    if first_error_only and not known[j]:
                        break
                assert any(not known[j] for j in names if j in known)
                steps += 1
            return steps

        failed = rounds(False, False)
        shared = rounds(True, False)
        incomplete = rounds(True, True)
        assert (failed, shared, incomplete) == (top, 1, top-1)
        print("true key", key, "disjoint, shared, first error only", failed, shared, incomplete)


def lengths():
    # At the first possible exceptional row, illustrate the charges, without
    # enumerating its exponentially many candidate strings.
    n = 1 << 16
    m = n*n
    e = 16
    full = m**e
    rounds = full // (m+2)**3
    log = (m+1).bit_length()
    t = 10 * log
    assert log**3 < n and log**3 < t**4
    assert 2**(t+1) < full and rounds + 1 < 2**(3*n-1)
    # Leading terms only, with representative inner space exponent 10.
    queries = (rounds+1) * m*m
    payload = queries + m**10
    assert queries * payload * m < full*full
    print("illustrative log exponents", log, (full-1).bit_length(),
          rounds.bit_length(), 3*n-1)


if __name__ == "__main__":
    small()
    keys(4)
    lengths()
