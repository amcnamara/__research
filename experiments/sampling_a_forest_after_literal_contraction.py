"""Exact uniform table-forest sampling after signed binary implication contraction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, prod
from random import Random, SystemRandom

from anchored_independent_center_trap import zero_gauge
from sampling_a_random_clause_forest import BITS, ForestLaw, greedy_forest, implication_components, padded_image
from two_block_raw_spin_search import loss


def lifted_word(word, mapping):
    return tuple(word[abs(v)-1] ^ int(v < 0) for v in mapping)


class Quotient:
    """Collapse binary literal SCCs, then group the residual clauses by full support."""

    def __init__(self, n, rows):
        component = implication_components(n, (row for row in rows if len(row) == 2))
        labels = {}
        mapping = []
        for i in range(1, n+1):
            pos, neg = component[i], component[-i]
            if pos == neg:
                raise ValueError('inconsistent binary implications')
            if pos not in labels:
                label = len(labels)//2+1
                labels[pos], labels[neg] = label, -label
            mapping.append(labels[pos])
        self.sites = len(labels)//2
        self.mapping = tuple(mapping)
        groups = defaultdict(list)
        for row in rows:
            literals = {mapping[abs(v)-1] * (1 if v > 0 else -1) for v in row}
            if any(-v in literals for v in literals):
                continue
            if not literals:
                raise ValueError('empty residual clause')
            scope = tuple(sorted(map(abs, literals)))
            # Signed SCC substitution can identify two old literals in one row.
            groups[scope].append(tuple(v if v in literals else -v for v in scope))
        self.scopes = tuple(sorted(groups))
        self.tables = []
        for scope in self.scopes:
            forbidden = {tuple(int(v < 0) for v in row) for row in groups[scope]}
            self.tables.append(frozenset(bits for bits in product(BITS, repeat=len(scope))
                                         if bits not in forbidden))

    def law(self, kept):
        return ForestLaw(self.sites, [self.scopes[j] for j in kept],
                         tables=[self.tables[j] for j in kept])

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        order = list(range(len(self.scopes)))
        rng.shuffle(order)
        kept = greedy_forest(self.scopes, order)
        return kept, lifted_word(self.law(kept).sample(rng), self.mapping)


def paired_cells(k, petals=40, fields=3, ring=True):
    if k < 1 or (ring and k < 3) or petals < 2 or fields < 1:
        raise ValueError('a ring needs three cells, a cell needs two opposite pairs and one field per hub')
    rows, cells = [], []
    next_site = 1
    for _ in range(k):
        a, left, right, alias = range(next_site, next_site+4)
        switches = tuple(range(next_site+4, next_site+4+petals))
        next_site += 4+petals
        rows.extend(((right, alias), (-right, -alias)))
        for c in switches:
            rows.extend(((a, left, c), (a, -alias, -c)))
        auxiliaries = []
        for hub in (a, left, right):
            for _ in range(fields):
                u, v = next_site, next_site+1
                next_site += 2
                auxiliaries.extend((u, v))
                rows.extend(((-hub, u, v), (-hub, u, -v), (-hub, -u, v)))
        cells.append((a, left, right, alias, switches, tuple(auxiliaries)))
    if ring:
        rows.extend((-cell[0], -cells[(j+1)%k][0]) for j, cell in enumerate(cells))
    return rows, cells


def degree_four_presentation(rows):
    """Split high-occurrence names into two-work-occurrence aliases on a directed cycle."""
    degree = Counter(abs(v) for row in rows for v in row)
    following = max(degree)+1
    names, arcs = {}, []
    for v, d in sorted(degree.items()):
        if d <= 4:
            continue
        size = (d+1)//2
        copies = [v, *range(following, following+size-1)]
        following += size-1
        names[v] = iter(c for c in copies for _ in range(2))
        arcs.extend((-i, j) for i, j in zip(copies, copies[1:]+copies[:1]))
    result = []
    for row in rows:
        rewritten = []
        for lit in row:
            v = abs(lit)
            name = next(names[v]) if v in names else v
            rewritten.append(name if lit > 0 else -name)
        result.append(tuple(rewritten))
    return result+arcs


def lift_to_printed(word, image, rng):
    printed, _, _, fibers = image
    n = max(abs(v) for row in printed for v in row)
    bits = [rng.randrange(2) for _ in range(n)]
    for v, labels in fibers.items():
        for j in labels:
            bits[j-1] = word[v-1]
    return tuple(bits)


def quotient_controls():
    examples = [
        (4, [(1, 2), (-1, -2), (1, 2, 3), (1, -2, 3), (-1, 3), (4,)]),
        (5, [(1, 2), (-1, -2), (-2, 3), (2, -3), (1, 3, 4), (-1, -3, 4)]),
        (6, [(-1, 2, 3), (-1, 2, -3), (-1, -2, 3), (3, 4, 5), (-2, -4, 5)]),
    ]
    atoms = full = 0
    for n, rows in examples:
        q = Quotient(n, rows)
        for word in product(BITS, repeat=q.sites):
            agrees = all(tuple(word[v-1] for v in scope) in table
                         for scope, table in zip(q.scopes, q.tables))
            assert agrees == (loss(lifted_word(word, q.mapping), rows) == 0)
            full += 1
        forests = {tuple(sorted(greedy_forest(q.scopes, order))) for order in permutations(range(len(q.scopes)))}
        for kept in forests:
            law = q.law(kept)
            for word in product(BITS, repeat=q.sites):
                ok = all(tuple(word[v-1] for v in q.scopes[j]) in q.tables[j] for j in kept)
                assert law.draw_probability(word) == F(int(ok), law.count)
                atoms += 1
    try:
        Quotient(2, [(1, 2), (1, -2), (-1, 2), (-1, -2)])
    except ValueError as exc:
        assert str(exc) == 'inconsistent binary implications'
    else:
        raise AssertionError('inconsistent binary strongly connected component accepted')
    return full, atoms


def working_cycle(rng):
    tested = 0
    for k in (3, 4, 9, 24):
        pairs = [(i, i%k+1) for i in range(1, k+1)]
        for _ in range(8):
            signs = [rng.choice((-1, 1)) for _ in pairs]
            rows = [(a*signs[abs(a)-1], b*signs[abs(b)-1]) for i, j in pairs for a, b in ((-i, j), (i, -j))]
            rng.shuffle(rows)
            q = Quotient(k, rows)
            assert q.sites == 1 and q.scopes == () and q.law([]).count == 2
            image = padded_image(rows)
            for b in BITS:
                source = lifted_word((b,), q.mapping)
                assert loss(source, rows) == loss(lift_to_printed(source, image, rng), image[0]) == 0
                tested += 1
    return tested


def one_cell_controls():
    # Enumerate all feasible orientations of both exterior connector bits and both link retentions.
    b = 64
    lower = F(b**3, b*(b+2)**2+4*(b+1)**2)
    counts = []
    for plus, minus, link_l, link_r, out_l, out_r in product(BITS, repeat=6):
        weights = {}
        for a, u, v in product(BITS, repeat=3):
            allowed = not (a and (link_l*out_l or link_r*out_r))
            choices = b**(3-a-u-v)
            choices *= 2**(plus*bool(a or u)+minus*bool(a or v))
            weights[a, u, v] = int(allowed)*choices
        p = F(weights[0, 0, 0], sum(weights.values()))
        if plus and minus:
            counts.append(p)
        else:
            assert p >= F(b**3, b**3+4*((b+1)**3-b**3))
    assert min(counts) == lower == F(65536, 73921) > F(7, 8)
    assert F(767, 32*40) < F(3, 5) and 4**3*55**5 < 128**5
    assert F(13627, 32*512) < F(5, 6) < lower and F(3, 2)**5*(1-lower/3)**6 < F(99, 100)**6
    assert F(3, 2)**24*F(11, 12)**153 < F(4, 5)

    # Enumerate every full microscopic word of a cell with two third bits and one table per hub.
    rows, cells = paired_cells(1, petals=2, fields=1, ring=False)
    q = Quotient(max(abs(v) for row in rows for v in row), rows)
    a, left, right, _, switches, _ = cells[0]
    groups = [j for j, table in enumerate(q.tables) if len(table) == 5]
    petals = [j for j in range(len(q.tables)) if j not in groups]
    assert len(groups) == 3 and len(petals) == 4
    forests = {tuple(sorted(greedy_forest(q.scopes, (*groups, *order)))) for order in permutations(petals)}
    compared = 0
    profiles = []
    for kept in forests:
        law = q.law(kept)
        selected = set(kept)-set(groups)
        assert len(selected) == 2
        both = [set(q.scopes[j]) for j in selected]
        assert both[0] & both[1] == {q.mapping[a-1]}
        enumerated, profile = Counter(), Counter()
        for word in product(BITS, repeat=q.sites):
            ok = all(tuple(word[v-1] for v in q.scopes[j]) in q.tables[j] for j in kept)
            assert law.draw_probability(word) == F(int(ok), law.count)
            source = lifted_word(word, q.mapping)
            hubs = tuple(source[v-1] for v in (a, left, right))
            if ok:
                enumerated[hubs] += 1
                profile[hubs[0], loss(source, rows)] += 1
                if not any(hubs):
                    assert loss(source, rows) == len(switches)
            compared += 1
        for (a0, a1, a2), count in enumerated.items():
            assert count == 4**(3-a0-a1-a2) * 2**(bool(a0 or a1)+bool(a0 or a2))
        assert len(enumerated) == 8
        profiles.append(profile)
    return len(counts), len(forests), compared, profiles


def native_loss_histogram(k, petals, fields):
    """Count full quotient words by lifted loss on the retained path with one missing ring link."""
    b = 4**fields
    zero = Counter({i: 2*b*b*comb(petals-1, i) for i in range(petals)})
    zero[0] += (1 << petals)*b
    zero[petals] = (1 << (petals-2))*b**3
    one = Counter({0: (1 << petals)*(b+1)**2})
    profiles = zero, one
    result = Counter()
    for first in BITS:
        states = {(first, j): w for j, w in profiles[first].items()}
        for _ in range(1, k):
            after = Counter()
            for (prior, total), w in states.items():
                for a in BITS:
                    if a and prior:
                        continue
                    for price, ways in profiles[a].items():
                        after[a, total+price] += w*ways
            states = after
        for (last, total), w in states.items():
            result[total+first*last] += w
    return result


def ring_profile_controls(profiles):
    literal = native_loss_histogram(3, 2, 1)
    checked = 0
    for cells in product(profiles, repeat=3):
        for missing in range(3):
            total = Counter()
            for labels in product(*(cell.items() for cell in cells)):
                a = [entry[0][0] for entry in labels]
                if any(a[i]*a[(i+1)%3] for i in range(3) if i != missing):
                    continue
                price = sum(entry[0][1] for entry in labels)+a[missing]*a[(missing+1)%3]
                total[price] += prod(entry[1] for entry in labels)
            assert total == literal
            checked += 1
    return checked


def resolved_control(q, rows, cells, rng):
    # Eliminate each opposite pair with its shared third bit and group the identical resolvents.
    kept_tables = [(s, t) for s, t in zip(q.scopes, q.tables) if len(t) != 7]
    for a, left, right, _, _, _ in cells:
        scope = tuple(q.mapping[v-1] for v in (a, left, right))
        kept_tables.append((scope, frozenset(bits for bits in product(BITS, repeat=3) if any(bits))))
    scopes, tables = zip(*kept_tables)
    order = list(range(len(scopes)))
    rng.shuffle(order)
    selected = greedy_forest(scopes, order)
    assert len(selected) == len(scopes)-1
    missing, = set(range(len(scopes)))-set(selected)
    assert len(scopes[missing]) == 2
    law = ForestLaw(q.sites, [scopes[j] for j in selected], tables=[tables[j] for j in selected])
    ends = set(scopes[missing])
    for force_failed_link in (False, True):
        word = list(law.sample(rng))
        if force_failed_link:
            for a, left, right, _, _, helpers in cells:
                word[q.mapping[a-1]-1] = int(q.mapping[a-1] in ends)
                for v in (left, right, *helpers):
                    word[q.mapping[v-1]-1] = 1
        for a, left, right, _, switches, _ in cells:
            x, u, v = (word[q.mapping[i-1]-1] for i in (a, left, right))
            assert x or u or v
            if not x and (not u or not v):
                for c in switches:
                    word[q.mapping[c-1]-1] = int(not u)
        failed_link = int(all(word[i-1] for i in ends))
        assert loss(lifted_word(word, q.mapping), rows) == failed_link
        if failed_link:
            a, left, right, _, _, helpers = next(cell for cell in cells if q.mapping[cell[0]-1] in ends)
            word[q.mapping[a-1]-1] = 0
            for v in (left, right, *helpers):
                word[q.mapping[v-1]-1] = 1
        assert loss(lifted_word(word, q.mapping), rows) == 0


def printed_controls(rng):
    draws = rows_scored = 0
    last = bounded = None
    for k, petals, bounded_degree in ((3, 40, False), (5, 40, False), (14, 40, False), (3, 512, True)):
        base, cells = paired_cells(k, petals=petals)
        rows = degree_four_presentation(base) if bounded_degree else base
        degree = Counter(abs(v) for row in rows for v in row)
        assert max(degree.values()) == (4 if bounded_degree else 91)
        signs = {v for row in rows for v in row}
        assert all(-v in signs for v in signs)
        q = Quotient(max(degree), rows)
        original = Quotient(max(abs(v) for row in base for v in row), base)
        assert q.scopes == original.scopes and q.tables == original.tables
        assert len(q.scopes) == (2*petals+10)*k
        image = padded_image(rows)
        printed = image[0]
        native_degree = Counter(abs(v) for row in printed for v in row)
        assert len(printed) == len(set(printed)) == (13627 if bounded_degree else 767)*k
        assert all(len(set(map(abs, row))) == 3 for row in printed) and max(native_degree.values()) == 6
        if not bounded_degree:
            disjoint = [(-i, j) for sites in image[3].values() for i, j in zip(sites[::2], sites[1::2])]
            assert len(disjoint) == 153*k and len({abs(v) for row in disjoint for v in row}) == 306*k
            assert set(disjoint).issubset(image[1])
        gauge, gauged, _, _ = zero_gauge(printed)
        perfect = [1]*q.sites
        for a, _, _, _, _, _ in cells:
            perfect[q.mapping[a-1]-1] = 0
        witness = lifted_word(perfect, q.mapping)
        assert loss(witness, rows) == loss(lift_to_printed(witness, image, rng), printed) == 0
        for _ in range(3 if bounded_degree else 16):
            kept, source = q.draw(rng)
            assert len(kept) == 12*k-1
            assert all(j in kept for j, table in enumerate(q.tables) if len(table) == 5)
            zero_cells = sum(not any(source[v-1] for v in cell[:3]) for cell in cells)
            loss0 = loss(source, rows)
            lift = lift_to_printed(source, image, rng)
            signed = tuple(b ^ gauge[j] for j, b in enumerate(lift, 1))
            assert loss(signed, gauged) == loss(lift, printed) == loss0 >= petals*zero_cells
            rows_scored += len(printed)
            draws += 1
            if bounded_degree:
                bounded = k, zero_cells, loss0
            else:
                last = k, zero_cells, loss0
        if not bounded_degree:
            histogram = native_loss_histogram(k, petals, 3)
            assert sum(histogram.values()) == q.law(kept).count
            passed = F(sum(w for j, w in histogram.items() if 32*j < 767*k), sum(histogram.values()))
            assert 0 < passed < F(4, 5)**k
            print(f'At k={k} the exact native probability below 767k/32 is {float(passed):.10g}.')
        # Use a separate seed so the positive control does not alter the proposal records.
        resolved_control(q, rows, cells, Random(36173+k))
    return draws, rows_scored, last, bounded


if __name__ == '__main__':
    rng = Random(2360791)
    full, atoms = quotient_controls()
    print(f'Checked {full} full quotient equivalences and {atoms} exact tree atom probabilities.')
    print(f'Both coherent signs gave perfect printed words on {working_cycle(rng)} gauged cycle lifts.')
    local, forests, compared, profiles = one_cell_controls()
    print(f'Checked {local} full two-petal conditional tables, all 48 smaller masks and {compared} literal words '
          f'on all {forests} small petal forests.')
    print(f'All {ring_profile_controls(profiles)} triangle forests reproduce the whole native loss distribution.')
    draws, rows_scored, last, bounded = printed_controls(rng)
    print(f'All {draws} sampled words match their coherent lifts across {rows_scored} printed-row checks.')
    for k, zero, failed in (last, bounded):
        print(f'Final k={k} draw has {zero} all-zero cells and fails {failed} printed clauses.')
