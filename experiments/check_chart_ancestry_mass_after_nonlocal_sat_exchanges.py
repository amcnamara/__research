"""Check the original folded-row ancestry calculation after nonlocal old-clause exchanges."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, perm

from connected_five_clause_folded_sat_fixture import old_chain
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import connect_and_complement
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchanged_source


def exchanged_path(k, swaps):
    rows = list(old_chain(k))
    changed = set()
    for i, j in swaps:
        assert i != j and i not in changed and j not in changed
        a, b = rows[i], rows[j]
        rows[i] = (*a[:2], abs(b[2]) * (1 if a[2] > 0 else -1))
        rows[j] = (*b[:2], abs(a[2]) * (1 if b[2] > 0 else -1))
        changed.update((i, j))
    return tuple(rows), changed


def incidence(rows, marks):
    at = defaultdict(list)
    for i, row in enumerate(rows):
        assert len(row) == len(set(map(abs, row))) == 3 and any(v > 0 for v in row)
        for v in row:
            at[abs(v)].append(i)
    assert all(len(clauses) == 5 for clauses in at.values())
    touched = [sum(i in marks for i in clauses) for clauses in at.values()]
    theta = Fraction(len(marks), len(rows))
    assert Fraction(sum(touched), 5*len(at)) == theta
    # Two right clauses, conditional on the same designated site.
    bad = sum(i in marks or j in marks for clauses in at.values() for i in clauses for j in clauses)
    joint = Fraction(bad, 25*len(at))
    safe = Fraction(sum((5-a)**2 for a in touched), 25*len(at))
    assert joint == 1 - safe <= Fraction(9, 5) * theta
    return at, theta, joint


def paired_outer_checks():
    count = 0
    for side, spacing in product((1, 2, 3), (2, 5, 23)):
        source = exchanged_source(side, spacing)
        at, theta, joint = incidence(source.rows, source.changed)
        assert joint == Fraction(8, 5)*theta
        touched_sites = {v for v, ids in at.items() if any(i in source.changed for i in ids)}
        assert len(touched_sites) == 3*len(source.active)
        assert all(sum(i in source.changed for i in at[v]) == 2 for v in touched_sites)
        count += 25*len(at)
        if side == 1 and spacing == 2:
            # Two distinct identical outer copies. The signed left questions share one site in each.
            totals = Counter()
            for left in at.values():
                for right in at.values():
                    for a, b, c, d in product(left, left, right, right):
                        totals[any(i in source.changed for i in (a, b, c, d))] += 1
            assert Fraction(totals[True], totals.total()) == 1-(1-joint)**2
            count += totals.total()
    for k, pairs in ((4, 1), (8, 1), (17, 1), (32, 1), (32, 8), (48, 16)):
        rows, marked = exchanged_path(k, [(5*i+2, 5*(k-pairs+i)+2) for i in range(pairs)])
        at, theta, joint = incidence(rows, marked)
        clean_scopes = {tuple(sorted(map(abs, row))) for i, row in enumerate(rows) if i not in marked}
        assert all(tuple(sorted(map(abs, rows[i]))) not in clean_scopes for i in marked)
        assert joint == Fraction(9, 5)*theta
        assert all(sum(i in marked for i in ids) <= 1 for ids in at.values())
        count += 25*len(at)
    print("Outer comparisons on actual degree-five clauses", count, flush=True)


def subsets(mask):
    current = mask
    while True:
        yield current
        if not current:
            break
        current = (current-1) & mask


def signed_name(mask, support):
    other = support ^ mask
    return 2*min(mask, other) + int(other < mask)


# The one-coordinate F3S control uses one uniform first right table on seven satisfying
# inputs (128 choices), then independent optional right flips of probability 1/4.
UNIT = 128 * 4**7


@lru_cache(None)
def chart_atoms(forbidden, slot, f):
    support = 255 ^ (1 << forbidden)
    optional = sum(1 << y for y in range(8)
                   if support & (1 << y) and f & (1 << ((y >> slot) & 1)))
    forced = support ^ optional
    proper = Counter()
    collision = 0
    for extra in subsets(optional):
        difference = forced | extra
        weight = 3**(optional.bit_count() - extra.bit_count()) * 4**(7 - optional.bit_count())
        for first in subsets(support):
            x = signed_name(first, support)
            y = signed_name(first ^ difference, support)
            if x // 2 == y // 2:
                collision += weight
            else:
                proper[x, y] += weight
    assert sum(proper.values()) + collision == UNIT
    return proper, collision


def price(k, a, b):
    assert 0 <= a <= k and 0 <= b <= k
    return Fraction(a+b) - Fraction(a*b, k) if k else Fraction(0)


def cap_checks():
    count = 0
    for s in range(1, 20):
        for bad, k in product(range(s+1), repeat=2):
            lower = max(0, bad - (s-k))
            upper = min(k, bad)
            for a, b in product(range(lower, upper+1), repeat=2):
                assert price(s, bad, bad) - 2*(s-k) <= price(k, a, b) <= price(s, bad, bad)
                count += 1
    print("Simultaneous trimming capacities", count, flush=True)


def fixed_constants():
    eps = Fraction(1, 2**25)
    end = Fraction(1, 10**6)
    upper = (1+eps)**2*(1+end)/((1-eps)*(1-2*eps))
    assert 2*upper < Fraction(201, 100)
    assert Fraction(9, 5)*upper < Fraction(1801, 1000)
    assert Fraction(8, 5)*upper < Fraction(1601, 1000)
    common_loss = 1 - ((1-eps)/(1+eps))*(1-2*eps)
    lower = (1-Fraction(1, 2**49))*(1-end)*(1-Fraction(50, 9)*common_loss)/(1+eps)
    assert lower > Fraction(999998, 1000000)
    x = Fraction(8, 5*37)
    d = upper*(x-x*x/4) + Fraction(1, 1024)
    charge = Fraction(2475, 137)*(4*d/(1+3*d) + (1+end)*Fraction(1, 2**49))/(1-end)
    assert charge < Fraction(2795, 1000) < Fraction(45, 16)
    print("Fixed-precision multiplicative bounds", float(lower), float(upper),
          "stub native charge", float(charge), flush=True)


def actual_folded_banks(rows, marked, unordered):
    at, _, ideal = incidence(rows, marked)
    records = []
    total = collision = mixed_atoms = exclusive_atoms = 0
    touched_outer = 0
    for v, ids in at.items():
        degree_changed = sum(i in marked for i in ids)
        p = Fraction(degree_changed, 5)
        touched_outer += bool(p)
        for canonical in (0, 1):
            signed = []
            for f in (canonical, 3 ^ canonical):
                sides = defaultdict(lambda: [0, 0])
                for i in ids:
                    row = rows[i]
                    scope = tuple(sorted(map(abs, row)))
                    forbidden = sum(1 << scope.index(-lit) for lit in row if lit < 0)
                    atoms, lost = chart_atoms(forbidden, scope.index(v), f)
                    total += UNIT
                    collision += lost
                    for pair, multiplicity in atoms.items():
                        key = tuple(sorted(pair)) if unordered else pair
                        sides[scope, key][int(i in marked)] += multiplicity
                bad = sum(tainted for clean, tainted in sides.values() if not clean)
                good = sum(clean+tainted for clean, tainted in sides.values() if clean)
                mixed_atoms += sum(bool(clean and tainted) for clean, tainted in sides.values())
                exclusive_atoms += sum(not clean for clean, _ in sides.values())
                assert bad <= 5*UNIT*p
                signed.append((good, bad))
            records.append((p, signed))
    assert ideal == sum(2*p-p*p for p, _ in records) / len(records)
    return records, Fraction(collision, total), ideal, Fraction(touched_outer, len(at)), mixed_atoms, exclusive_atoms


def folded_trim_checks(label, rows, marked, unordered):
    banks, q, ideal, touched, mixed, exclusive = actual_folded_banks(rows, marked, unordered)
    assert 0 < q < Fraction(1, 2) and exclusive
    if label == "overlapping":
        assert mixed
    else:
        assert not mixed
    rho = Fraction(1, 32)
    eta = Fraction(1, 16)
    ratios = []
    trials = 0
    for direction, priority in product((-1, 0, 1), ("clean first", "bad first")):
        data = []
        for _, signed in banks:
            # Extremal legal atomwise rounding, followed by opposite trimming orders.
            rounded = [((32-direction)*clean, (32+direction)*bad) for clean, bad in signed]
            k = min(clean + bad for clean, bad in rounded)
            if k:
                bads = [min(k, bad) if priority == "clean first" else max(0, k-clean)
                        for clean, bad in rounded]
                data.append((k, *bads))
        m = 2*sum(k for k, _, _ in data)
        assert Fraction(m, 32*4*5*UNIT*(len(banks)//2)) >= (1-rho)*(1-2*q)
        scale = 16 * m**29
        weighted = failed = 0
        for k, a, b in data:
            copies = (scale + k**29 - 1) // k**29
            stars = copies*k**30
            # Choose one row in each bank at any given pair of positions.
            bad_pairs = k*k-(k-a)*(k-b)
            failed += copies * k**28 * bad_pairs
            weighted += stars
            assert stars * price(k, a, b)/k == copies * k**28 * bad_pairs
        actual = Fraction(failed, weighted)
        bound = (1+eta)*(1+rho)*ideal/((1-rho)*(1-2*q))
        assert actual <= bound
        ratios.append(float(actual))
        trials += len(data)
    print("Folded literal atoms", label, "unordered", unordered, "mixed/exclusive", mixed, exclusive, "q", str(q),
          "shared-site mass", str(ideal), "touched sites", str(touched), "bank prices", trials,
          "actual range", round(min(ratios), 7), round(max(ratios), 7), flush=True)


def cyclic_checks():
    cases = 0
    for k in (60, 61, 64, 97, 512):
        injections = perm(k, 60)
        assert injections == comb(k, 60)*factorial(60) and injections % 225 == 0
        for take, offset, length in product((1, 2, 7, 31), (0, 1, 14, 17, 224), (1, 3, 224, 225, 226, 1024)):
            bad = [a < 2 or b >= 13 for a in range(15) for b in range(15)]
            copies = 2*take*injections*length
            quot, rem = divmod(copies, 225)
            assert quot*sum(bad) + sum(bad[(offset+j) % 225] for j in range(rem)) == copies*sum(bad)//225
            counts = [sum((offset+j) % 225 == a for j in range(length)) for a in range(225)]
            assert min(counts) == length//225 and max(counts) == (length+224)//225
            cases += 1
    print("Actual injection loops and arbitrary cyclic offsets", cases, flush=True)


def omission_packet():
    # Two initially disjoint primary frames. Fresh names on their only link belong
    # to the left representative's tile, including when that link is cut.
    primary = [tuple(range(1, 61)), tuple(range(61, 121))]
    base = connect_and_complement(primary, 3, complete_connectors=True)
    connector = tuple(frame for frame in base if max(map(abs, frame)) > 120)
    start = len(base) - len(connector)
    assert len(connector) == 2*31**2 and start == 12 and base[start:] == connector
    right, = {abs(v) for frame in connector for v in frame if 61 <= abs(v) <= 120}
    full = 0
    crossing = []
    for frame in connector:
        selected = []
        for a, b in product(range(15), repeat=2):
            quartet = frame[2*a:2*a+2] + frame[30+2*b:32+2*b]
            selected.append(right in map(abs, quartet))
        full += sum(selected)
        crossing.append(selected)
    assert Fraction(full, 225*len(connector)) == Fraction(2, 31)
    counts = []
    for length in (1, 3, 224, 225, 226, 451):
        raw = sum(table[((start+i)*length + j) % 225] for i, table in enumerate(crossing)
                  for j in range(length))
        assert (length//225)*full <= raw <= ((length+224)//225)*full
        counts.append(raw)
    print("Full omission packet", len(connector), full, "cyclic crossings", counts, flush=True)


if __name__ == "__main__":
    paired_outer_checks()
    cap_checks()
    fixed_constants()
    cyclic_checks()
    omission_packet()
    # The first true long swap makes two scopes absent from every clean clause.
    # Adding two neighboring changes makes distinct signed charts share printed row atoms.
    for unordered in (False, True):
        folded_trim_checks("exclusive", *exchanged_path(4, [(2, 17)]), unordered)
        folded_trim_checks("overlapping", *exchanged_path(4, [(2, 7), (3, 18)]), unordered)
