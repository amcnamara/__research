"""Price separate signed trims and rescore the two public readers on the same native clauses."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random
from unittest.mock import patch

from check_chart_ancestry_mass_after_nonlocal_sat_exchanges import UNIT, chart_atoms
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import encode_frames, numbered_rows
from fractional_pieces_on_contaminated_numbered_sat_quotients import fractional_numbered_pair
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
import nonlocal_five_clause_exchanges_on_a_stub_expander as exchanges
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import bank_counts


def check_capacity(common, left, right):
    s, k = sum(common), sum(left)
    assert sum(right) == k and len(common) == len(left) == len(right)
    assert all(0 <= a <= c and 0 <= b <= c for a, b, c in zip(left, right, common))
    mismatches = k*k - sum(a*b for a, b in zip(left, right))
    assert s*mismatches <= k*(s*s - sum(c*c for c in common))
    return mismatches


def all_small_trims():
    count = equalities = 0
    for colors in (2, 3, 4):
        for common in product(range(1, 6), repeat=colors):
            if sum(common) > 10:
                continue
            layers = defaultdict(list)
            for bank in product(*(range(c+1) for c in common)):
                layers[sum(bank)].append(bank)
            for k, banks in layers.items():
                for a, b in product(banks, repeat=2):
                    m = check_capacity(common, a, b)
                    equalities += k > 0 and sum(common)*m == k*(sum(common)**2-sum(c*c for c in common))
                    count += 1
    # Opposite trims double the normalized disagreement. Unnormalized cost is exactly preserved.
    assert check_capacity((1, 1), (1, 0), (0, 1)) == 1
    print("Ordered simultaneous trims and positive-mass equalities", count, equalities, flush=True)


def homes_and_incidence(source):
    homes = {}
    incident = defaultdict(list)
    for j, row in enumerate(source.rows):
        scope = tuple(sorted(map(abs, row)))
        i = j//5
        assert {3*i+1, 3*i+2} <= set(scope)
        assert homes.setdefault(scope, i) == i
        for x in scope:
            incident[x].append(j)
    assert all(len(js) == 5 for js in incident.values())
    return homes, incident


def shifted_intervals():
    pairs = explicit = 0
    for side, spacing in ((1, 2), (1, 9), (1, 64), (2, 9), (3, 23)):
        src = exchanges.exchanged_source(side, spacing, old_gauge=301)
        _, incident = homes_and_incidence(src)
        active = set(src.active)
        theta = F(len(src.changed), len(src.rows))
        distances = Counter()
        remote = 0
        for x, js in incident.items():
            local = [j for j in js if j not in src.changed]
            if (x-1) % 3 < 2:
                assert len({j//5 for j in js}) == 1
            else:
                assert max(j//5 for j in local)-min(j//5 for j in local) <= 2
                if (x-1)//3 in active:
                    assert len(local) == 3
                    remote += sum(i != j and (i not in local or j not in local) for i,j in product(js, repeat=2))
            distances.update(abs(i//5-j//5) for i,j in product(js, repeat=2))
        assert F(remote, distances.total()) == 7*theta/15
        pairs += distances.total()
        for width in (2, 5, 11, 19, 73):
            numerator = sum(count*min(width, d) for d, count in distances.items())
            actual = F(numerator, width*distances.total())
            assert actual <= 7*theta/15 + F(2, 3*width)
            if side == 1 and width <= 11:
                counted = sum((i//5+z)//width != (j//5+z)//width for js in incident.values()
                              for i,j in product(js, repeat=2) for z in range(width))
                assert counted == numerator
                explicit += width*distances.total()
    eps = F(1, 2**25)
    distortion = (1+eps)**2 / ((1-eps)*(1-2*eps))
    cycle = F(1, 10**6)
    def joint_price(raw):
        d = distortion*raw + F(1, 1024)
        return F(2475, 137)*(4*d/(1+3*d) + (1+cycle)*F(1, 2**49))/(1-cycle)
    assert joint_price(F(7, 165)) < F(111, 40) < F(139, 50) < F(45, 16)
    assert joint_price(F(1, 10))/2 < F(2801, 1000) < F(45, 16)
    assert joint_price(F(1, 600)) < F(19, 100)
    print("Old ordered pairs, literal shifts, limiting joint prices", pairs, explicit,
          *(float(joint_price(z)) for z in (F(7, 165), F(1, 10), F(1, 600))), flush=True)


def cyclic_ball(side, x, radius):
    return {(a+2*x*b) % side for a in range(-radius, radius+1)
            for b in range(abs(a)-radius, radius-abs(a)+1)}


def shear_sheets():
    checked = orderings = 0
    for side, spacing in ((3, 3), (5, 4), (11, 3), (23, 2)):
        src = exchanges.exchanged_source(side, spacing)
        _, incident = homes_and_incidence(src)
        k = len(src.rows)//5
        theta = F(len(src.changed), 5*k)
        def cell(home):
            return divmod(home//(8*spacing), side)
        nearby = {x: cyclic_ball(side, x, 2) for x in range(side)}
        remote = seams = 0
        for site, js in incident.items():
            i = (site-1)//3
            if (site-1) % 3 < 2:
                assert all(j//5 == i for j in js)
                continue
            x, y = cell(i)
            active = i % spacing == 0
            stub = i//spacing % 8
            marked = [j for j in js if active and stub in (0, 1, 4, 5) and j % 5 == 4]
            assert len(marked) == int(active and stub in (0, 1, 4, 5))
            remote += sum((a in marked) != (b in marked) for a,b in product(js, repeat=2))
            seam = any(cell(j)[0] != x for j in (i-1, i+1) if 0 <= j < k)
            if seam:
                seams += 1
            for j in js:
                if not seam and j not in marked:
                    xx, yy = cell(j//5)
                    assert xx == x and (yy-y) % side in nearby[x]
        assert seams == 2*(side-1)
        assert F(remote, 25*3*k) == 2*theta/15
        checked += 25*3*k
    for side in (4, 5, 6):
        for x in range(side):
            for r in (0, 1, 2):
                origin = cyclic_ball(side, x, r)
                assert len(origin) <= (2*r+1)**2
                for y in range(side):
                    other = {(i+y) % side for i in origin}
                    choices = agreements = 0
                    for order in permutations(range(side)):
                        a = next(i for i in order if i in origin)
                        b = next(i for i in order if i in other)
                        agreements += a == b
                        choices += 1
                    assert F(agreements, choices) == F(len(origin & other), len(origin | other))
                    orderings += choices
    print("Shear-sheet ordered pairs and independent first-center orders", checked, orderings, flush=True)


def folded_multiplicities():
    src = exchanges.exchanged_source(1, 2, old_gauge=301)
    homes, incident = homes_and_incidence(src)
    checked = duplicates = crossed = 0
    for x in (4, 9):  # repeated scopes of an inactive a; distinct homes at an active c
        for first_f in (0, 1):
            original = Counter(j//5 for j in incident[x])
            colors = sorted(original)
            common = tuple(33*UNIT*original[i] for i in colors)
            banks = []
            for sign, f in enumerate((first_f, 3 ^ first_f)):
                atoms = Counter()
                lost = 0
                for j in incident[x]:
                    row = src.rows[j]
                    scope = tuple(sorted(map(abs, row)))
                    forbidden = sum(1 << scope.index(-lit) for lit in row if lit < 0)
                    proper, collision = chart_atoms(forbidden, scope.index(x), f)
                    lost += collision
                    for (left, right), weight in proper.items():
                        pair = tuple(sorted((left, right)))
                        duplicates += (scope, pair) in atoms
                        atoms[scope, pair] += weight
                assert atoms.total()+lost == 5*UNIT
                by_color = Counter()
                for (scope, (left, right)), weight in atoms.items():
                    factor = 31+(left+2*right+sum(scope)+sign) % 3
                    by_color[homes[scope]] += factor*weight
                banks.append(tuple(by_color[i] for i in colors))
            k = min(map(sum, banks))
            for ascending in (False, True):
                trimmed = []
                for sign, bank in enumerate(banks):
                    values = list(bank)
                    excess = sum(values)-k
                    for j in sorted(range(len(colors)), reverse=bool(sign)^ascending):
                        take = min(excess, values[j])
                        values[j] -= take
                        excess -= take
                    assert excess == 0
                    trimmed.append(values)
                mismatches = check_capacity(common, *trimmed)
                assert mismatches == sum(a*b for i,a in enumerate(trimmed[0])
                                         for j,b in enumerate(trimmed[1]) if i != j)
                crossed += int(mismatches > 0)
                checked += 1
    assert duplicates and crossed
    print("Folded bank prices, accumulated duplicate tokens, nonzero prices", checked, duplicates, crossed, flush=True)


def signed_socket_words():
    src = exchanges.exchanged_source(1, 9, old_gauge=301)
    tile = {}

    def note_domains(proto, seed):
        proto = tuple(proto)
        encoded = encode_frames(proto, seed)
        for (raw, _), (frame, _) in zip(proto, encoded[::2], strict=True):
            for ((old_row, _, _), _), name in zip(raw, frame, strict=True):
                home = old_row//5
                assert tile.setdefault(abs(name), home) == home
        return encoded

    with patch.object(exchanges, "encode_frames", note_domains):
        inv = exchanges.exchange_inventory(src, subset=(0, 1), heavy=3)
    base = tuple(frame for frame, times in inv for _ in range(times))
    lift = SocketLift(base, 8, 8, Random(81023), by_sign=True)
    phase = {i: int(i % 7 < 3) for i in tile}
    coords = {clone: (i, phase[i]) for i, cloud in lift.clouds.items() for clone in cloud}

    def tally(lifted, coordinates):
        rows = ordinary_rows(lifted)
        stars = {abs(rows[j][0]): rows[j:j+30] for j in range(0, len(rows), 30)}
        return bank_counts(stars, coordinates, True)

    full = tally(tuple((0, frame) for frame in base for _ in range(8)), {i: (i, phase[i]) for i in tile})
    count = sum(w.total() for w in full.values())
    cross = sum(w.total() for e, w in full.items() if len({tile[i] for i in e}) > 1)
    assert count == 225*len(lift.labels) and 0 < cross < count
    before = tuple(lift.materialize())
    assert tally(before, coords) == full
    swaps = 0
    for ports in lift.groups.values():
        distinct = next(((a,b) for a,b in combinations(ports, 2) if a[0] != b[0] and lift.edge(a)[1] != lift.edge(b)[1]), None)
        if distinct:
            lift.swap(*distinct)
            swaps += 1
        if swaps == 48:
            break
    after = tuple(lift.materialize())
    assert swaps == 48 and before != after and tally(after, coords) == full
    print("Signed switches, literal full comparisons per layout, crossing comparisons", swaps, count, cross, flush=True)


def returned_words():
    reference = None
    for side, spacing in ((1, 64), (1, 9), (3, 3)):
        src = exchanges.exchanged_source(side, spacing, old_gauge=301)
        selected = (0, 1) if side == 1 else (32, 33, 34, src.permutations[1][32], src.permutations[1][34])
        inv = exchanges.exchange_inventory(src, subset=selected, heavy=3)
        raw = numbered_rows(inv, 4)
        if side == 1 and reference is not None:
            assert raw == reference
        if reference is None:
            reference = raw
        if side == 3:
            assert selected == (32, 33, 34, 12, 30) and raw != reference
        pivots = len(raw)//30
        cases = ((120, 18000, 0), (6240, 17264, 136)) if side == 1 else (
            (120, 52200, 0), (23016, 50384, 608))
        for decorated in (False, True):
            printed = [c for block in print_native(raw, decorated)[2] for c in block]
            Random(2607).shuffle(printed)
            names = {abs(lit) for clause in printed for lit in clause}
            for reader, (errors, deletion, cost) in zip((verified_ordered_cut_pair, fractional_numbered_pair), cases):
                pair = reader(printed)
                assert (pair.method, pair.block_length, pair.measured_errors, pair.charged_deletion) == (
                    "full signed banks", 2, errors, deletion)
                for w in pair.words:
                    assert w.keys() == names and set(w.values()) <= {0, 1}
                    failures = sum(all(w[abs(lit)] == int(lit < 0) for lit in clause) for clause in printed)
                    assert failures == cost and 16*cost < 45*pivots
                assert pair.costs == (cost, cost)
                print("Returned words", spacing, len(printed), reader.__name__, errors, deletion, pair.costs, flush=True)


if __name__ == "__main__":
    all_small_trims()
    shifted_intervals()
    shear_sheets()
    folded_multiplicities()
    signed_socket_words()
    returned_words()
