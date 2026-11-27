"""Check universal pin queries, the 3-CNF selector, and its NAND pinning."""

from itertools import combinations, product
from random import Random


def switch_formula(n, edges):
    # Primary variables come first, then the selector and the private triples.
    z = n + 1
    fresh = z + 1
    copies = []
    clauses = []
    for edge in edges:
        positive = list(range(fresh, fresh + 3))
        negative = list(range(fresh + 3, fresh + 6))
        fresh += 6
        copies.append((positive, negative))
        clauses += [tuple(positive), tuple(-i for i in negative)]
        for i, p, m in zip(edge, positive, negative):
            primary = i + 1
            clauses += [(z, -p, primary), (z, p, -primary),
                        (-z, -m, primary), (-z, m, -primary)]
    return fresh - 1, z, copies, clauses


def clause_masks(clauses):
    return [(sum(1 << (i - 1) for i in clause if i > 0),
             sum(1 << (-i - 1) for i in clause if i < 0)) for clause in clauses]


def raw_word_ok(masks, word):
    return all(word & pos or ~word & neg for pos, neg in masks)


def switch_pin_witness(n, edges, z, copies, pins):
    for selector in (0, 1):
        settings = dict(pins)
        if settings.get(z, selector) != selector:
            continue
        settings[z] = selector
        consistent = True
        for edge, pair in zip(edges, copies):
            for vertex, copy in zip(edge, pair[selector]):
                if copy in settings:
                    x = vertex + 1
                    if settings.get(x, settings[copy]) != settings[copy]:
                        consistent = False
                    settings[x] = settings[copy]
        if not consistent:
            continue
        for x in range(1, n + 1):
            settings.setdefault(x, 1 - selector)
        for edge, pair in zip(edges, copies):
            for vertex, active, inactive in zip(edge, pair[selector], pair[1 - selector]):
                settings[active] = settings[vertex + 1]
                settings.setdefault(inactive, selector)
            if not any(settings[v] for v in pair[0]) or all(settings[v] for v in pair[1]):
                consistent = False
        if consistent:
            return sum(value << (x - 1) for x, value in settings.items())
    return None


def test_switch_pins(rng):
    totals = feasible = 0
    for n, edges in [(3, [(0, 1, 2)]), (4, [(0, 1, 2), (1, 2, 3)])]:
        nv, z, copies, clauses = switch_formula(n, edges)
        masks = clause_masks(clauses)
        words = [x for x in range(1 << nv) if raw_word_ok(masks, x)]
        for _ in range(160):
            sites = rng.sample(range(1, nv + 1), rng.randrange(nv + 1))
            pins = {x: rng.randrange(2) for x in sites}
            want_mask = sum(1 << (i - 1) for i in sites)
            want_bits = sum(value << (i - 1) for i, value in pins.items())
            expected = any(x & want_mask == want_bits for x in words)
            witness = switch_pin_witness(n, edges, z, copies, pins)
            assert expected == (witness is not None)
            if witness is not None:
                assert witness & want_mask == want_bits and raw_word_ok(masks, witness)
            feasible += expected
            totals += 1
    return totals, feasible


def test_switch_universal(rng):
    n = 5
    possible = list(combinations(range(n), 3))
    checked = yes = nand_checks = 0
    for edge_mask in range(1 << len(possible)):
        edges = [e for j, e in enumerate(possible) if edge_mask >> j & 1]
        _, z, copies, clauses = switch_formula(n, edges)
        # Erasing the selector leaves equalities forcing both incidence copies
        # equal to the primary bit. Evaluate the remaining CNF on all such rows.
        erased = clause_masks([tuple(i for i in c if abs(i) != z) for c in clauses])
        colorable = common = False
        for colors in range(1 << n):
            colorable |= all(len({colors >> i & 1 for i in edge}) == 2 for edge in edges)
            row = colors
            for edge, pair in zip(edges, copies):
                for v, p, m in zip(edge, *pair):
                    if colors >> v & 1:
                        row |= 1 << (p - 1) | 1 << (m - 1)
            common |= raw_word_ok(erased, row)
        assert common == colorable
        yes += common
        checked += 1
        masks = clause_masks(clauses)
        for _ in range(2):
            row = (1 << n) - 1
            want = True
            for positive, negative in copies:
                a, b = rng.randrange(2), rng.randrange(2)
                for i in positive:
                    row |= 1 << (i - 1)
                row |= 1 << (negative[0] - 1)
                row |= a << (negative[1] - 1) | b << (negative[2] - 1)
                want &= not (a and b)
            assert raw_word_ok(masks, row) == want
            nand_checks += 1
    assert 0 < yes < checked
    return checked, yes, nand_checks


def dnf_common(terms, free, pins, n):
    def fixed(mask, values):
        return [(m & ~mask, val & ~mask) for m, val in terms
                if not ((val ^ values) & mask & m)]

    indices = [i for i in range(n) if free >> i & 1]
    options = []
    for bits in product(range(2), repeat=len(indices)):
        v = sum(b << i for i, b in zip(indices, bits))
        options.append(fixed(free, v))
    for choices in product(*options):
        mask, vals = pins
        for m, v in choices:
            if (vals ^ v) & mask & m:
                break
            mask |= m
            vals |= v
        else:
            return True
    return False


def test_dnf_common(rng):
    count = 0
    for n in range(2, 7):
        for _ in range(100):
            terms = []
            for _ in range(rng.randrange(1, 7)):
                m = rng.randrange(1 << n)
                terms.append((m, m & rng.randrange(1 << n)))
            free = sum(1 << i for i in rng.sample(range(n), rng.randrange(3)))
            pins = rng.randrange(1 << n) & ~free
            vals = pins & rng.randrange(1 << n)
            expected = False
            for x in range(1 << n):
                if x & pins == vals and not x & free:
                    expected |= all(any((x | u) & m == v for m, v in terms)
                                    for u in range(1 << n) if not u & ~free)
            assert dnf_common(terms, free, (pins, vals), n) == expected
            count += 1
    return count


if __name__ == "__main__":
    rng = Random(19723)
    pins, feasible = test_switch_pins(rng)
    graphs, colorable, nand = test_switch_universal(rng)
    print(f"{pins} pinned switch tests ({feasible} feasible)")
    print(f"{graphs} free-selector hypergraphs ({colorable} colorable), {nand} NAND tests")
    print(f"{test_dnf_common(rng)} DNF universal-pin comparisons")
