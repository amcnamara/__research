"""Exact cluster recoloring on the odd wall sector of a signed cycle."""

from fractions import Fraction
from math import comb

from equality_cycle_cluster_burn_in import advance, wall_word


def odd_rows(n, t):
    counts = range(1, n + 1, 2)
    rows = {}
    for j in counts:
        row = dict.fromkeys(counts, Fraction(0))
        for opened in range(j, n + 1):
            bonds = comb(n - j, opened - j) * t ** (opened - j) * (1 - t) ** (n - opened)
            for count in range(1, opened + 1, 2):
                row[count] += bonds * comb(opened, count) / 2 ** (opened - 1)
        assert sum(row.values()) == 1
        rows[j] = row
    return rows


def enumerate_signed_bonds(n, t, rows):
    # Three negative signs give the same odd sector as one, with different spin lifts.
    signed_walls = [wall_word(spins, n) ^ 7 for spins in range(1 << n)]
    labels = set(signed_walls)
    checked = 0
    for old in labels:
        eligible = ((1 << n) - 1) ^ old
        retained = eligible
        row = dict.fromkeys(labels, Fraction(0))
        while True:
            probability = (1 - t) ** retained.bit_count() * t ** (eligible ^ retained).bit_count()
            allowed = [wall for wall in signed_walls if not wall & retained]
            assert len(allowed) == 2 ** (n - retained.bit_count())
            atom = probability / len(allowed)
            for wall in allowed:
                row[wall] += atom
            if not retained:
                break
            retained = (retained - 1) & eligible
        assert sum(row.values()) == 1
        for new, observed in row.items():
            births = (new & ~old).bit_count()
            old_count = old.bit_count()
            product = (Fraction(1, 2) ** old_count * (t / 2) ** births
                       * (1 - t / 2) ** (n - old_count - births))
            assert observed == 2 * product
            checked += 1
        for k in rows:
            assert sum(value for wall, value in row.items() if wall.bit_count() == k) == rows[old.bit_count()][k]
    return checked


def check(n, t, steps, enumerate_spins=False):
    rows = odd_rows(n, t)
    checked = enumerate_signed_bonds(n, t, rows) if enumerate_spins else 0
    weights = {j: comb(n, j) * t ** j for j in rows}
    total = sum(weights.values())
    target = {j: q / total for j, q in weights.items()}
    assert advance(target, rows) == target
    observed = {j: Fraction(j == 1) for j in rows}
    p, alpha = t / (1 + t), (1 - t) / 2
    eta = (1 - t / 2) ** (n - 1)
    moments = []
    for s in range(1, steps + 1):
        observed = advance(observed, rows)
        u = p * (1 - alpha ** s)
        v = u + alpha ** s
        low, high = (1 - eta) ** (s - 1), (1 + eta) ** (s - 1)
        a, b = (1 - p) ** 2 / (1 - u), p ** 2 / u
        proxy_moment = 0
        for j, q in observed.items():
            freq = Fraction(j, n)
            factor = freq * v / u + (1 - freq) * (1 - v) / (1 - u)
            proxy = 2 * comb(n, j) * u ** j * (1 - u) ** (n - j) * factor
            assert low * proxy <= q <= high * proxy
            proxy_moment += 2 * comb(n, j) * a ** (n - j) * b ** j / factor
        proxy_moment /= (1 - (1 - 2 * p) ** n) ** 2
        moment = sum(target[j] ** 2 / q for j, q in observed.items())
        assert proxy_moment / high <= moment <= proxy_moment / low
        assert moment >= 1 and (not moments or moment <= moments[-1])
        moments.append(moment)
    return checked, moments


def main():
    entries = 0
    for n in range(3, 7):
        for t in (Fraction(1, 10), Fraction(1, 3), Fraction(4, 5)):
            checked, _ = check(n, t, 5, enumerate_spins=True)
            entries += checked
    print(f"Verified {entries} signed spin/bond transition entries and five successive odd wall laws per case.")
    for n in (12, 24, 48):
        _, moments = check(n, Fraction(1, 3), 4)
        print(f"n={n}, C after sweeps 1–4: " + ", ".join(f"{float(c):.9f}" for c in moments))


if __name__ == "__main__":
    main()
