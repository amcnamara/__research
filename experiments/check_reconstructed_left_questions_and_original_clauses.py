"""Conditional bank frequency checks and exact original one-round clause reconstruction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks, select_word, selector_relations
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from rounding_named_pauli_clause_measurements import ordinary_loss, symplectic


def real_atoms():
    banks = [[Counter(), Counter()] for _ in range(3)]
    for _, i, s, a, b, h, w in actual_atoms():
        banks[i][s][(*sorted((a, b)), h)] += w
    return banks


def real_anchors():
    banks = real_atoms()
    membership = defaultdict(set)
    for i, arms in enumerate(banks):
        for j, arm in enumerate(arms):
            for e in arm:
                membership[e].add((i, j))
    classes = Counter(frozenset(s) for s in membership.values())
    unique = Counter()
    for s, k in classes.items():
        for t, l in classes.items():
            match = s & {(i, 1-j) for i, j in t}
            if len(match) == 1:
                unique[next(iter(match))] += k*l
    assert sorted(unique.values()) == [881344]*2+[993728]*4
    return len(membership), len(classes), sum(unique.values())


def observed_histograms():
    banks = real_atoms()
    # Several original queries share this signed folded record, which occurs on one side of each.
    shared = set.intersection(*(set(arm[0]) | set(arm[1]) for arm in banks))
    common = min(shared)
    chosen = []
    rng = Random(190603)
    for arms in banks:
        opts = []
        for arm in arms:
            pair = [common] if common in arm else []
            pair += rng.sample(sorted(set(arm)-set(pair)), 2-len(pair))
            total = sum(arm[k] for k in pair)
            opts.append({k: F(arm[k], total) for k in pair})
        chosen.append(opts)
    hist = Counter()
    expected = {}
    for i, (p, q) in enumerate(chosen):
        weight = F(i+1, 6)
        for l, r in ((p, q), (q, p)):
            expected[frozenset(l), frozenset(r)] = (weight/2, [l, r])
        arms = []
        for law in (p, q):
            (x, a), (y, b) = sorted(law.items())
            arms.append([((x,)*j+(y,)*(15-j), comb(15, j)*a**j*b**(15-j)) for j in range(16)])
        for (left, wl), (right, wr) in product(*arms):
            hist[tuple(sorted((left, right)))] += weight*wl*wr
    found = ObservedBanks(hist).identify(1)
    assert found == expected
    return len(hist), len(found), sum(v[0] for v in found.values())


def faces():
    all_laws = []
    for missing in range(8):
        domain = 255 ^ (1 << missing)
        names = [x for x in range(256) if x & ~domain == 0 and x < (x ^ domain)]
        banks = [[set(), set()] for _ in range(3)]
        for j, side in product(range(3), range(2)):
            forced = sum(1 << y for y in range(8) if y != missing and (y >> j) & 1 == side)
            for a, b in combinations(names, 2):
                for h in (0, 1):
                    if forced & ~(a ^ b ^ (domain if h else 0)) == 0:
                        banks[j][side].add((1+a, 1+b, h))
        all_laws.append(banks)
    return all_laws


def cube_controls():
    measures = faces()
    verdicts = successes = unit_marks = 0
    for mask in range(1, 256):
        domains = [i for i in range(8) if mask >> i & 1]
        true = [[frozenset().union(*(measures[i][j][s] for i in domains))
                 for s in (0, 1)] for j in range(3)]
        # Six raw unit records in any single domain suffice to isolate all six signed queries.
        first = domains[0]
        valid = [v for v in range(8) if v != first][:-1]
        for j, s in product(range(3), range(2)):
            candidates = set(product(range(3), range(2)))
            for z in valid:
                record = (1, 1+(1 << z), 1)
                for wanted in (0, 1):
                    if record in true[j][s ^ wanted]:
                        candidates &= {(i, t) for i, t in candidates if record in true[i][t ^ wanted]}
                        unit_marks += 1
            assert candidates == {(j, s)}
        neighbors = defaultdict(set)
        for arms in true:
            for arm in arms:
                for x, y, _ in arm:
                    neighbors[x].add(y)
                    neighbors[y].add(x)
        assert len({frozenset(v) for v in neighbors.values()}) == len(neighbors)
        observed, local = selector_relations(true, 3)
        assert len(local) == 1 and len(observed) == 3
        indices, passed = local[0]
        for y in range(8):
            normal = [None]*3
            for i in range(3):
                active = tuple(sorted(true[i][(y >> i) & 1]))
                place, bit = next((k, bank) for k, arms in enumerate(observed)
                                  for bank in range(2) if arms[bank] == active)
                normal[place] = bit
            key = tuple(normal[i] for i in indices)
            assert (key in passed) == (y not in domains)
            successes += key in passed
            verdicts += 1
    return verdicts, successes, unit_marks


def actual_words(horn):
    rng = Random(51604+horn)
    measures = faces()
    if horn:
        # Exactly five occurrences per variable, connected and linear. Hide a common Horn gauge.
        flips = [rng.randrange(2) for _ in range(15)]
        scopes = []
        for i, j in product(range(5), repeat=2):
            labels = (i, 5+j, 10+(i+j) % 5)
            hole = sum((flips[x] ^ bit) << k for k, (x, bit) in enumerate(zip(labels, (1, 1, (i+j) % 3 == 0))))
            scopes.append((labels, [hole]))
    else:
        scopes = [((0, 1, 2), [1, 2, 3, 4, 5])]
    bank_sets = defaultdict(lambda: [set(), set()])
    variable_gauge = defaultdict(lambda: rng.randrange(2))
    permutation = list(range(1, 1+256*len(scopes)))
    rng.shuffle(permutation)
    ext_gauge = [rng.randrange(2) for _ in permutation]
    for block, (variables, holes) in enumerate(scopes):
        for j, v in enumerate(variables):
            for side in (0, 1):
                records = set.union(*(measures[h][j][side] for h in holes))
                for a, b, phase in records:
                    u, w = (256*block+site-1 for site in (a, b))
                    edge = (*sorted((permutation[u], permutation[w])), phase ^ ext_gauge[u] ^ ext_gauge[w])
                    bank_sets[v][side ^ variable_gauge[v]].add(edge)
    supports = [tuple(frozenset(b) for b in arms) for arms in bank_sets.values()]
    word, selection, mode = select_word(supports, 3)
    assert mode == ("Horn" if horn else "binary")
    banks = sorted({tuple(sorted(tuple(sorted(arm)) for arm in arms)) for arms in supports})
    old = dict(word)
    printer = FoldedStarPrint(2)
    for i, arms in enumerate(banks):
        pivot = 1+max(word)+i
        old[pivot] = selection[i]
        for _ in range(2):
            indices = rng.sample(range(65), 60)
            q = rng.randrange(1, 16)
            options = [a for a in range(1, 16) if a != q and not symplectic(a, q, 2)]
            rows = []
            for s, edges in enumerate(arms):
                for k in range(15):
                    a, b, h = rng.choice(edges)
                    sign = rng.randrange(2)
                    pos = 2*(15*s+k)
                    rows.append((s, (-1)**sign*a, (-1)**(sign ^ h)*b, indices[pos:pos+2],
                                 rng.choice(options), rng.randrange(2)))
            printer.star(pivot, q, rng.randrange(2), rows)
    raw = printer.lift_word(old)
    assert ordinary_loss(printer.clauses, raw) == 0
    measured = []
    for decorated in (False, True):
        _, _, blocks = print_native(printer.clauses, decorated)
        native, rename = transformed([row for block in blocks for row in block], rng)
        complete = lift_named_word(printer.clauses, raw, decorated)
        pictured = {abs(v): complete[k] ^ (v < 0) for k, v in rename.items()}
        assert ordinary_loss(native, pictured) == 0
        measured.append((len(native), len(pictured)))
    return mode, len(scopes), len(banks), len(word), len(printer.clauses), measured


if __name__ == "__main__":
    print("Five-clause signed records, membership types and unique paired anchors", real_anchors())
    print("Anonymous full 15+15 histograms, exact oriented laws and total mass", observed_histograms())
    print("Recovered source assignments on all 255 local formulas and their signed marks", cube_controls())
    print("Perfect words from the hidden genuine query supports", [actual_words(b) for b in (False, True)])
