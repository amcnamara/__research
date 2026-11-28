"""Exact wall probabilities and reverse importance moments for cycle recoloring."""

from fractions import Fraction
from math import comb


def wall_word(spins, size):
    rotated = (spins >> 1) | ((spins & 1) << (size - 1))
    return spins ^ rotated


def spin_kernel(size, t):
    """Enumerate retained bonds and color whole spin components independently."""
    words = [wall_word(spins, size) for spins in range(1 << size)]
    full = (1 << size) - 1
    rows = {}
    for old in sorted(set(words)):
        eligible = full ^ old
        row = dict.fromkeys(set(words), Fraction(0))
        bonds = eligible
        while True:
            bond_prob = (1 - t) ** bonds.bit_count() * t ** (eligible ^ bonds).bit_count()
            # Every spin coloring constant on these bonds has the same probability.
            colorings = [w for w in words if not w & bonds]
            prob = bond_prob / len(colorings)
            for new in colorings:
                row[new] += prob
            if not bonds:
                break
            bonds = (bonds - 1) & eligible
        assert sum(row.values()) == 1
        rows[old] = row
    return rows


def count_kernel(size, t):
    """Transition on even counts from the binomial number of opened edges."""
    counts = range(0, size + 1, 2)
    rows = {}
    for old in counts:
        row = dict.fromkeys(counts, Fraction(0))
        for opened in range(old, size + 1):
            prob = comb(size - old, opened - old) * t ** (opened - old) * (1 - t) ** (size - opened)
            if opened == 0:
                row[0] += prob
                continue
            per_pattern = prob / (1 << (opened - 1))
            for new in range(0, opened + 1, 2):
                row[new] += comb(opened, new) * per_pattern
        assert sum(row.values()) == 1
        rows[old] = row
    return rows


def advance(law, rows):
    return {new: sum(law[old] * rows[old][new] for old in rows) for new in rows}


def moment_checks(size, t, steps, compare_spins):
    rows = count_kernel(size, t)
    q = {k: Fraction(k == 0) for k in rows}
    unnormalized = {k: comb(size, k) * t**k for k in rows}
    total = sum(unnormalized.values())
    target = {k: value / total for k, value in unnormalized.items()}
    assert advance(target, rows) == target
    if compare_spins:
        spins = spin_kernel(size, t)
        for x, transition in spins.items():
            for k in rows:
                assert rows[x.bit_count()][k] == sum(prob for y, prob in transition.items() if y.bit_count() == k)
            for y, prob in transition.items():
                product = Fraction(1, 2) ** x.bit_count()
                newly_set = (y & ~x).bit_count()
                product *= (t / 2) ** newly_set * (1 - t / 2) ** (size - x.bit_count() - newly_set)
                assert prob == 2 * product - (1 - t)**size * (x == y == 0)
        spin_law = {x: Fraction(x == 0) for x in spins}
    p = t / (1 + t)
    alpha = (1 - t) / 2
    epsilon = ((1 - t) / (1 - t / 2))**size / 2
    eta = (1 - t / 2)**size
    moments = []
    for s in range(1, steps + 1):
        q = advance(q, rows)
        if compare_spins:
            spin_law = advance(spin_law, spins)
            assert all(prob * comb(size, x.bit_count()) == q[x.bit_count()] for x, prob in spin_law.items())
        u = p * (1 - alpha**s)
        lower, upper = (1 - epsilon)**s, (1 + eta)**(s - 1)
        for k in q:
            proxy = 2 * comb(size, k) * u**k * (1 - u)**(size - k)
            assert lower * proxy <= q[k] <= upper * proxy
        a, b = (1 - p)**2 / (1 - u), p**2 / u
        proxy_moment = ((a + b)**size + (a - b)**size) / (1 + (1 - 2 * p)**size)**2
        moment = sum(target[k]**2 / q[k] for k in q)
        assert proxy_moment / upper <= moment <= proxy_moment / lower
        assert a + b == 1 + (p - u)**2 / (u * (1 - u))
        assert moment >= 1 and (not moments or moment <= moments[-1])
        moments.append(moment)
    return moments


if __name__ == "__main__":
    entries = 0
    for n in range(3, 7):
        for odds in (Fraction(1, 10), Fraction(1, 3), Fraction(4, 5)):
            moment_checks(n, odds, 5, compare_spins=True)
            entries += 4 ** (n - 1)
    print(f"Spin and bond enumeration verified {entries:,} one-step wall probabilities and five successive laws per case.")
    for n in (12, 24, 48):
        result = moment_checks(n, Fraction(1, 3), 4, compare_spins=False)
        print(f"Cycle length {n}, odds 1/3, sweeps 1 through 4: " + ", ".join(f"{float(v):.8f}" for v in result))
