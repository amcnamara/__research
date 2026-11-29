"""Literal tests for the small-component hard reduction and the two reconstruction algorithms."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, isqrt
from random import Random

import networkx as nx

from balanced_pivot_degree_reduction import common_price, compiled_sections, section_layout
from check_endpoint_votes_on_the_complete_paired_printer import literal_lifts
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import lift_table, ordinary_rows, smooth_sections
from small_components_of_the_balanced_exterior import ExteriorComponents, disclose_roles, exact_replication_scale, native_word


def outer_question_counts():
    total = questions = 0
    for q in (5, 7, 11, 19):
        base = [(i, q+(i+j) % q, 2*q+(i+2*j) % q) for i in range(q) for j in range(5)]
        assert set(Counter(x for row in base for x in row).values()) == {5}
        assert all(len(set(row)) == 3 for row in base)
        fibers = Counter()
        for c, d in permutations(range(3), 2):
            for first, second in product(base, repeat=2):
                for a, b in product(first, second):
                    fibers[3*q*c+a, 3*q*d+b] += 1
        assert set(fibers.values()) == {25}
        total += fibers.total()
        questions += len(fibers)
    return total, questions


def compile_controls():
    # Each old signed pair lies in one right question. The left questions use both.
    balanced = {80: ([(1, 2), (-4, -5)], [(-2, 3), (5, -6)]),
                81: ([(2, -3), (4, 6), (5, 6)], [(-1, -3), (-4, 5), (4, -6)])}
    for half in (1, 2, 15):
        for lengths in ((2, 3), (2, 4, 7), (1, 3, 5, 6)):
            scale = exact_replication_scale(lengths, half)
            assert all(k**(2*half)*(scale//k**(2*half-1)) == k*scale for k in lengths)
    clones = 4
    starts = section_layout(balanced, clones)
    parent = {start+i: (v-1)//3 for v, start in starts.items() for i in range(clones)}
    stars = []
    counts = Counter()
    for old, _, rows in compiled_sections(balanced, 1, clones, exact_replication_scale((2, 3), 1)):
        counts[old] += 1
        assert all(parent[abs(a)] == parent[abs(b)] for _, a, b in rows)
        stars.append(tuple(a for _, *pair in rows for a in pair))
    assert counts == {80: 288, 81: 432}
    # Use a bounded set of full stars for exact powered-walk and tuple enumeration.
    selected = [stars[i] for i in (0, 2, 31, 295, 310, 455)]
    degree = Counter(abs(v) for star in selected for v in star)
    next_cloud = 1
    cloud_parent = {}
    for v, d in sorted(degree.items()):
        size = (1+isqrt(d-1))**2
        for i in range(size):
            cloud_parent[next_cloud+i] = parent[v]
        next_cloud += size
    colors = Counter()
    concrete = []
    for i, star, weight in smooth_sections(selected, 1):
        colors[i] += weight
        assert all(cloud_parent[abs(a)] == cloud_parent[abs(b)] for a, b in zip(star[::2], star[1::2]))
        if i >= len(concrete):
            concrete.append(star)
    assert set(colors.values()) == {16**4}
    palette = [list(permutations(range(4))) for _ in concrete]
    final = ordinary_rows(lift_table(concrete, palette, 4))
    assert all(cloud_parent[1+(abs(a)-1)//4] == cloud_parent[1+(abs(b)-1)//4]
               for _, a, b in final)
    return len(stars), colors.total(), len(final)


def add_bicycle(rows, pivots, forbidden, fresh):
    t, a, b, c, d = range(fresh, fresh+5)
    pairs = [(-t, a), (-a, b), (-b, -t), (t, c), (-c, d), (-d, t)]
    colors = (0, 2, 1, 2, 0, 3)
    for (left, right), j in zip(pairs, colors):
        rows.append((-pivots[j] if forbidden[pivots[j]] else pivots[j], left, right))
    return fresh+5


def pad(rows, pivots, fresh, half=15):
    counts = Counter(r[0] for r in rows)
    for p in pivots:
        for s in (p, -p):
            assert counts[s] <= half
            for _ in range(half-counts[s]):
                rows.append((s, fresh, fresh+1))
                fresh += 2
    return rows


def coupled_rows(hole=None):
    pivots = (1, 2, 3, 4)
    fresh = 5
    rows = []
    for mask in range(16):
        banned = {p: (mask >> i) & 1 for i, p in enumerate(pivots)}
        # Colors zero and two occur twice. Alternate this pair evenly at each signed pivot.
        order = (1, 3, 2, 4) if mask.bit_count() % 2 == 0 else (3, 1, 4, 2)
        if mask != hole:
            fresh = add_bicycle(rows, order, banned, fresh)
    return pad(rows, pivots, fresh)


def role_control():
    rows = []
    # A true degree-thirty exterior and thirty degree-thirty pivots, all in one component.
    fresh = 32
    for p in range(1, 31):
        rows.append((p, 31, fresh))
        fresh += 1
    rows = pad(rows, range(1, 31), fresh)
    try:
        ExteriorComponents(rows)
    except ValueError:
        pass
    else:
        raise AssertionError("the deliberately colliding degree was silently accepted")
    updated = disclose_roles(rows)
    result = ExteriorComponents(updated)
    degrees = Counter(abs(v) for row in updated for v in row)
    assert len(updated) == 930 and degrees[31] == 31 and len(result.pivots) == 31
    assert all(degrees[v] != 30 for sites in result.sites.values() for v in sites)
    rng = Random(2391)
    for _ in range(64):
        bits = {v: rng.randrange(2) for row in rows for v in map(abs, row)}
        old_cost = literal_score(rows, bits)
        new_sites = {abs(v) for row in updated for v in row} - bits.keys()
        bits.update(dict.fromkeys(new_sites, 1))
        assert literal_score(updated, bits) == old_cost
    return len(result.sites), 64*len(updated)


def coupling_controls():
    rng = Random(610)
    comparisons = native = 0
    for hole in (None, 0, 7, 15):
        rows = coupled_rows(hole)
        received, switches = transformed(rows, rng)
        model = ExteriorComponents(received)
        assert len(rows) == 120 and len(model.pivots) == 4 and max(map(len, model.sites.values())) == 5
        assert set(Counter(tuple(sorted(pair)) for row in rows
                           for pair in combinations(map(abs, row), 2)).values()) == {1}
        tables = model.pivot_tables(9)
        for mask in range(16):
            pivots = {abs(switches[p]): ((mask >> (p-1)) & 1) ^ (switches[p] < 0) for p in range(1, 5)}
            best, word = model.complete_pivots(pivots, 5)
            assert best == sum(table.value(pivots) for table in tables) == int(mask != hole)
            assert literal_score(received, word) == best
            comparisons += len(rows)
        actual, word, peak = model.solve(9)
        assert peak == 4 and actual == int(hole is None) == literal_score(received, word)
        try:
            model.solve(3)
        except ValueError:
            pass
        else:
            raise AssertionError("an insufficient pivot width was accepted")
        for decorated in (False, True):
            physical = [r for block in print_native(received, decorated)[2] for r in block]
            shuffled, named = transformed(physical, rng)
            opt, out, (size, lower, _, _) = native_word(shuffled, 9)
            assert size == len(rows) and opt == lower == actual == literal_score(shuffled, out)
            sample_mask = 7
            locked = {}
            for p in range(1, 5):
                selected = named[abs(switches[p])]
                locked[abs(selected)] = ((sample_mask >> (p-1)) & 1) ^ (switches[p] < 0) ^ (selected < 0)
            score, completed, _ = native_word(shuffled, 5, pivots=locked)
            assert score == int(sample_mask != hole) == literal_score(shuffled, completed)
            assert all(completed[p] == value for p, value in locked.items())
            native += len(shuffled)
    return comparisons, native


def planar_grid(side):
    pivots = tuple(range(1, (side+1)**2+1))
    plant = {v: ((v*11 + v//3) % 7 < 3) for v in pivots}
    fresh = len(pivots)+1
    rows = []
    for i, j in product(range(side), repeat=2):
        v = 1+i*(side+1)+j
        corners = (v, v+1, v+side+2, v+side+1)
        banned = {p: int(plant[p]) ^ int(index == (i+2*j) % 4) for index, p in enumerate(corners)}
        fresh = add_bicycle(rows, corners, banned, fresh)
    return pad(rows, pivots, fresh)


def planar_controls():
    rng = Random(5509)
    ordinary = native = max_width = cuts = 0
    for side in (2, 4, 8):
        rows = planar_grid(side)
        base = ExteriorComponents(rows)
        images = {tuple(sorted(base.interaction[c])): c for c in base.sites if base.interaction.degree[c] == 4}
        minor_edges = set()
        for i, j in product(range(side), repeat=2):
            v = 1+i*(side+1)+j
            scope = (v, v+1, v+side+1, v+side+2)
            face = images[scope]
            minor_edges.update(tuple(sorted((v, p))) for p in base.interaction[face] if p != v)
        for i, j in product(range(side), repeat=2):
            v = 1+i*(side+1)+j
            if j+1 < side:
                assert (v, v+1) in minor_edges
            if i+1 < side:
                assert (v, v+side+1) in minor_edges
        received, _ = transformed(rows, rng)
        model = ExteriorComponents(received)
        assert nx.is_connected(model.interaction) and nx.check_planarity(model.interaction)[0]
        # Delete the private leaf components and contract face centers along their diagonal.
        assert sum(len(sites) == 5 for sites in model.sites.values()) == side**2
        for period in (2, 3, 6):
            cost, word, lower, cut, width = model.planar_word(period, 5)
            assert lower == 0 and cost == literal_score(received, word)
            assert cost <= 15*cut and period*cut <= len(model.pivots)
            if period == 6:
                assert 32*cost < 3*len(rows)
            ordinary += len(rows)
            max_width = max(max_width, width)
            cuts += cut
            if side == 2 and period == 6:
                # Begin at the incoming microscopic rows without supplying pivot identifiers.
                for decorated in (False, True):
                    printed = [row for block in print_native(received, decorated)[2] for row in block]
                    shuffled, _ = transformed(printed, rng)
                    loss, actual, (size, _, _, _) = native_word(shuffled, 5, period=6)
                    assert literal_score(shuffled, actual) == loss and 32*loss < 3*size
                    native += len(shuffled)
    return ordinary, native, cuts, max_width


def four_type_bank(length):
    rows = []
    for p in range(1, 4*length+1):
        family, orientation = divmod((p-1)//length, 2)
        for i in range(30):
            mixed = int(i >= 15) == family
            a, b = 4*length+2*i+1, 4*length+2*i+2
            rows.append((p if mixed else -p, -a if orientation else a,
                         -b if orientation ^ mixed else b))
    return rows


def exact_range_probability(length, flip=F(1, 2)):
    a, b = flip.numerator, flip.denominator
    weights = [comb(length, k)*a**k*(b-a)**(length-k) for k in range(length+1)]
    cumulatives = []
    for mass in (weights, weights[::-1]):
        cumulative = [0]
        for value in mass:
            cumulative.append(cumulative[-1]+value)
        cumulatives.append(cumulative)
    small_range = 0
    for lo in range(length+1):
        hi = min(length, lo+length//4)
        wider = narrower = 1
        for cumulative in cumulatives:
            wider *= (cumulative[hi+1]-cumulative[lo])**2
            narrower *= (cumulative[hi+1]-cumulative[lo+1])**2
        small_range += wider-narrower
    return 1-F(small_range, b**(4*length))


def adaptive_controls():
    rows = four_type_bank(2)
    pivots = sorted(ExteriorComponents(rows).pivots)
    history_nodes = biased_words = 0
    for seed in range(8):
        rng = Random(seed)
        exterior = {v: rng.randrange(2) for row in rows for v in map(abs, row) if v not in pivots}
        costs = defaultdict(lambda: [0, 0])
        for p, a, b in rows:
            if exterior[abs(a)] == (a < 0) and exterior[abs(b)] == (b < 0):
                costs[abs(p)][p < 0] += 1
        assert sum(sum(costs[p]) for p in pivots) == len(rows)//4
        terminal = Counter()
        def visit(rest, word, score, probability):
            nonlocal history_nodes
            if not rest:
                assert literal_score(rows, exterior | word) == score
                terminal[score] += probability
                return
            i = (seed+sum(word.values())) % len(rest)
            p = rest[i]
            children = rest[:i]+rest[i+1:]
            floor = F(2, 5)
            chance = floor if (sum(word.values())+p+seed) % 2 else 1-floor
            a, b = costs[p]
            assert (1-chance)*a+chance*b >= floor*(a+b)
            for bit, mass in ((0, 1-chance), (1, chance)):
                visit(children, word | {p: bit}, score+costs[p][bit], probability*mass)
            history_nodes += 1
        visit(pivots, {}, 0, F(1))
        assert terminal.total() == 1
        assert sum(k*v for k, v in terminal.items()) >= F(2, 5)*len(rows)/4
    for length in (1, 2):
        for flip in (F(1, 4), F(3, 8), F(2, 5), F(1, 2)):
            success = F(0)
            for bits in product((0, 1), repeat=4*length):
                counts = [sum(bits[n*length:(n+1)*length]) for n in range(4)]
                counts[:2] = [length-k for k in counts[:2]]
                if 4*(max(counts)-min(counts)) > length:
                    success += flip**sum(bits)*(1-flip)**(len(bits)-sum(bits))
                biased_words += 1
            assert success == exact_range_probability(length, flip)
    boundary = exact_range_probability(512, F(3,8))
    assert F(4,5) < boundary < F(5,6)
    return history_nodes, biased_words, float(boundary)


def fair_pivot_controls():
    rng = Random(4811)
    observed = native = direct = 0
    for length in (1, 2, 5, 16, 32, 64):
        rows = four_type_bank(length)
        model = ExteriorComponents(rows)
        assert len(model.sites) == 30 and set(map(len, model.sites.values())) == {2}
        zeros = dict.fromkeys(model.pivots, 0)
        assert model.complete_pivots(zeros, 2)[0] == 0
        if length < 3:
            trials = product((0, 1), repeat=4*length)
        else:
            trials = (tuple(rng.randrange(2) for _ in range(4*length)) for _ in range(16))
        passes = 0
        for k, bits in enumerate(trials):
            z = dict(enumerate(bits, 1))
            active = [sum(bits[j*length:(j+1)*length]) for j in range(4)]
            active[0] = length-active[0]
            active[1] = length-active[1]
            predicted = 15*(length-max(active)+min(active))
            loss, word = model.complete_pivots(z, 2)
            assert predicted == loss == literal_score(rows, word)
            passes += int(32*loss < 3*len(rows))
            observed += len(rows)
            if k == 0 and length == 16:
                native += literal_lifts(rows, word, loss, rng)
        if length < 3:
            assert F(passes, 2**(4*length)) == exact_range_probability(length)
            direct += 2**(4*length)
    tail = exact_range_probability(512)
    assert F(4,10**15) < tail < F(41,10**16)
    return direct, observed, native, float(tail)


def honest_load_controls():
    exact = Counter()
    for signs in product((-1, 1), repeat=15):
        # Pair reversal at a coherent all-one exterior. Every active slot is mixed.
        critical = sum(a < 0 and b < 0 for a, b in zip(signs, signs))
        exact[critical] += 1
    assert all(exact[k] == comb(15, k) for k in range(16))
    tails = [F(sum(max(k-u, 0)*n for k, n in exact.items()), exact.total()) for u in range(16)]
    radii = [(F(45,16)-tails[u])/u for u in range(1, 16)]
    assert max(radii) == radii[8] == F(28187, 98304) and tails[9] == F(7599, 32768)
    planted = sorted((k for k, count in exact.items() for _ in range(3*count)), reverse=True)
    boundary = F(45,16)*len(planted)
    assert [sum(planted[:d])-boundary for d in (28186, 28187, 28188)] == [-9, 0, 9]
    tested = 0
    for half in (1, 2, 3, 4):
        # Four equal-weight inactive tokens with a complement partner at fixed names.
        for equal_twins in range(3):
            tokens = [(1, 1), (-1, -1)]*equal_twins + [(1, -1), (-1, 1)]*(2-equal_twins)
            hist = Counter(sum(a < 0 and b < 0 for a, b in draw) for draw in product(tokens, repeat=half))
            q = F(equal_twins, 4)
            for k in range(half+1):
                assert F(hist[k], 4**half) == comb(half, k)*q**k*(1-q)**(half-k)
            tested += 4**half
    return exact.total(), tested, len(planted), int(boundary), float(radii[8])


def constants():
    eta = F(1, 2**25)
    extra = 18*eta
    far = (common_price(15, F(1, 4))-77*eta)/(1+extra)
    assert far > F(3, 32)
    exponents = []
    for repairs, denominator in ((F(0), 4000), (F(1,20), 100000)):
        # ln 2 < 0.7 and sqrt 2 < 1.415 give an exterior union entropy below 3 eta per old row.
        exponent = (F(4,15)*(F(1,32)-repairs/2-4*eta)**2-3*eta)/(1+extra)
        assert exponent > F(1,denominator)
        exponents.append(float(exponent))
    density = F(1,4) - (F(22,10)+9)*eta/4
    margin = F(2,5)*density-F(3,32)*(1+extra)
    bounded_pivot = (F(4,15)*margin**2-3*eta)/(1+extra)
    assert bounded_pivot > F(1,100000)
    return float(far), exponents


if __name__ == "__main__":
    print("Registered far floor and uniform pivot exponents", constants(), flush=True)
    print("Regular outer choices and distinct ordered left questions", outer_question_counts(), flush=True)
    print("Proportional full stars, walk paths and tuple-lifted rows", compile_controls(), flush=True)
    print("Disclosed exterior components and repaired literal scores", role_control(), flush=True)
    print("Incompatible local minima on old rows and full native rows", coupling_controls(), flush=True)
    print("Planar old scores, shuffled native rows, omitted pivots and measured width", planar_controls(), flush=True)
    print("Exact ranges, literal optimized rows, shuffled native rows and 2048-pivot passing mass", fair_pivot_controls(), flush=True)
    print("Adaptive history nodes, biased pivot words and finite critical passing mass", adaptive_controls(), flush=True)
    print("Paired sign vectors, literal inactive tuples, honest-load pivots, boundary cost and edit fraction", honest_load_controls(), flush=True)
