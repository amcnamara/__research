"""Exact controls for a free occurrence port in the two-clause attachment."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

from interior_selector_marginal import A, W, IDENTITY, bridge, mul, private
from passive_clause_packet_controls import printed_rows


BITS = (0, 1)
LOCALS = tuple(product(BITS, repeat=5))


def tests(x, word):
    z, target, sibling, p, q = word
    pairs = [(target, p), (sibling, 1-q)]
    for a, b in ((target, z), (sibling, z), (p, x), (q, x)):
        pairs.extend(((1-a, b), (a, 1-b)))
    return pairs


def pad(pair, version):
    a, b = pair
    return ((a, b, b), (a, b, a), (b, a, b), (b, a, a), (a, a, b), (b, b, a))[version % 6]


@lru_cache(None)
def gate(lam, selector, literals):
    return sum(lam**printed_rows(selector, g, literals).count(0) for g in BITS)


def exterior_words():
    changed = 0
    for x in BITS:
        repaired = (1, 1, 1, x, x)
        assert all(map(any, tests(x, repaired)))
        for word in LOCALS:
            old = tests(x, word)
            ordinary_loss = sum(not any(row) for row in old)
            assert (ordinary_loss == 0) == (word == repaired)
            for version in range(6):
                assert ordinary_loss == sum(not any(pad(p, version+j)) for j, p in enumerate(old))
            changed += 1
    # At each old assignment add the guards before splitting occurrences.
    # Include both a satisfiable and a contradictory old formula.
    for old_rows in (((1, 2), (-1, 2)), ((1,), (-1,), (2,))):
        for old_word in product(BITS, repeat=2):
            x = old_word[0]
            loss = sum(not any(old_word[abs(i)-1] == (i > 0) for i in row) for row in old_rows)
            assert min(loss+int(not (u or x))+int(not (u or not x)) for u in BITS) == loss
            assert min(loss+sum(not any(row) for row in tests(x, w)) for w in LOCALS) == loss
    return changed


def scalar_gates():
    comparisons = patterns = 0
    for x in BITS:
        repair = (1, 1, 1, x, x)
        for word in LOCALS:
            if word[1]:
                continue
            old, new = tests(x, word), tests(x, repair)
            fail = next(i for i, row in enumerate(old) if not any(row))
            for lam in (F(1, 7), F(1, 2**96)):
                for version in range(6):
                    old_tables = [pad(row, version+i) for i, row in enumerate(old)]
                    new_tables = [pad(row, version+i) for i, row in enumerate(new)]
                    assert gate(lam, 1, old_tables[fail]) == 2*lam
                    possibilities = [[gate(lam, s, a)/gate(lam, s, b) for s in BITS]
                                     for a, b in zip(old_tables, new_tables)]
                    maximum = possibilities[fail][1]*prod(
                        max(opts) for i, opts in enumerate(possibilities) if i != fail)
                    assert maximum <= 2**10*lam
                    comparisons += 1
                    if version == 0 and lam == F(1, 7) and sum(not any(r) for r in old) == 1:
                        for states in product(BITS, repeat=10):
                            if states[fail]:
                                assert prod(opts[s] for opts, s in zip(possibilities, states)) <= maximum
                                patterns += 1
    return comparisons, patterns


def paired_packets(x, word, selectors, pin_selectors, layout, spacer):
    # Interleave rows of two separately selected private gates in each group.
    # Summing all four gate choices per group exactly sums all 10 private bits.
    gates = tests(x, word)
    lam = F(15*A+3, 15*A+5)
    mats = [mul(private(c), bridge(spacer)) for c in BITS]
    pin_values = [int(t or not bit) for bit, t in zip(word, pin_selectors)]
    factors = [mats[value] for value in pin_values]
    iso = lam**pin_values.count(0)
    for i, j, interleave in layout:
        grouped = []
        a, b = pad(gates[i], i), pad(gates[j], j)
        iso *= gate(lam, selectors[i], a)*gate(lam, selectors[j], b)
        for g, h in product(BITS, repeat=2):
            rows = printed_rows(selectors[i], g, a)+printed_rows(selectors[j], h, b)
            partial = IDENTITY
            for position in interleave:
                partial = mul(partial, mats[rows[position]])
            grouped.append(partial)
        factors.append([[sum(t[u][v] for t in grouped) for v in range(3)] for u in range(3)])
    result = mul(private(1, probe=True), bridge(spacer, 1))
    for mat in factors:
        result = mul(result, mat)
    return iso, sum(result[u][u] for u in range(3))


def physical_controls():
    rng = Random(1045)
    checked = 0
    for spacer, x in product((1, 2), BITS):
        for mode in ("active", "passive"):
            for _ in range(4):
                word = list(rng.choice(LOCALS))
                word[1] = int(mode == "passive")
                new = (1, 1, 1, x, x) if mode == "active" else (word[0], 0, *word[2:])
                states = [rng.randrange(2) for _ in range(10)]
                if mode == "active":
                    pins = [1]*5
                    states[next(i for i, r in enumerate(tests(x, word)) if not any(r))] = 1
                else:
                    pins = [rng.randrange(2) for _ in range(5)]
                    pins[1] = 0
                    for i in (0, 2, 3):
                        states[i] = 0
                ids = list(range(10))
                rng.shuffle(ids)
                layout = [(i, j, rng.sample(range(10), 10)) for i, j in zip(ids[::2], ids[1::2])]
                old_iso, old_mass = paired_packets(x, word, states, pins, layout, spacer)
                new_iso, new_mass = paired_packets(x, new, states, pins, layout, spacer)
                affected = sum(a != b for a, b in zip(word, new)) + 5*sum(
                    a != b for a, b in zip(tests(x, word), tests(x, new)))
                assert affected <= (55 if mode == "active" else 16)
                rho = F(W**spacer+2, W**spacer-1)
                ratio = F(old_mass, new_mass)*new_iso/old_iso
                assert 1/rho**(2*affected) <= ratio <= rho**(2*affected)
                checked += 1
    return checked


def original_constants():
    lam, zeta, good = F(1, 2**96), F(1, 6400), F(31, 32)
    assert 110 <= 3*42 and 32 <= 42
    assert 16*8*2**10/good**6 < 2**18
    assert 2*(1+lam)**3/good**4 < 3
    assert F(101, 100)*(1+zeta)*(1+lam)**2/2 < F(51, 100)
    assert F(101, 100)*(1+zeta)/16 < F(64, 1000)
    assert 2**18*lam+F(51, 100)**16 < F(1, 4)
    assert 3*lam+F(64, 1000)**16 < F(1, 4)


if __name__ == "__main__":
    original_constants()
    local = exterior_words()
    products, states = scalar_gates()
    print(f"Verified {local} exterior/local words, {products} independently maximized gate ratios, "
          f"{states:,} explicit mixed selector patterns and {physical_controls()} interleaved physical ratios.")
    print("Verified the original-strength probability bounds and both shifted and ordinary bridges.")
