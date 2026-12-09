"""Check the core classification, optimal matchings, connected split lift and literal readout."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from random import Random

import networkx as nx

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compact_sat_words_from_four_row_cores import Core, FourRowSource, forbidden, split_source
from odd_right_labels_for_conditioned_folded_sat_queries import local_word, project
from projected_clause_labels_on_the_compact_sat_source import complete_from_local_labels


def local_checks():
    cases = Counter()
    requests = 0
    for raw in combinations_with_replacement(range(8), 4):
        for switch in range(8):
            bad = [x ^ switch for x in raw]
            allowed = [x for x in range(8) if x not in bad]
            core = Core.from_masks((1, 2, 3), switch, allowed)
            services = {x for x in range(8) if any(x & y == x for y in allowed)}
            matroid = all(any((a | (1 << j)) in services for j in range(3)
                              if (b & ~a) >> j & 1) for a in services for b in services
                          if a.bit_count() < b.bit_count())
            assert matroid == (not core.exclusive)
            for x in range(8):
                lost = min((x & ~y).bit_count() for y in allowed)
                assert (lost > bad.count(x)) == (core.paid and x == 7)
                if matroid:
                    packed = {0}
                    for slot in core.slots:
                        packed |= {y | (1 << j) for y in packed for j in range(3)
                                   if slot >> j & 1}
                    assert (x in services) == (x in packed)
                requests += 1
            cases[core.exclusive, core.paid] += 1
    assert cases == {(False, False): 2488, (True, False): 144, (False, True): 8}
    return cases, requests


def torus(side, rng):
    # One incidence per direction at each cell, giving three distinct names per clause.
    exterior = defaultdict(list)
    rows = []
    for i, j in product(range(side), repeat=2):
        start = 3*(i*side+j)+1
        sites = tuple(range(start, start+3))
        forbids = rng.choice(((0, 1, 2, 4), (0, 3, 5, 7), (0, 5, 6, 7),
                              (3, 5, 6, 7), (1, 2, 4, 6)))
        rows.extend(forbidden(sites, x) for x in forbids)
        for site, cell in zip(sites, ((i, j), ((i+1) % side, j), (i, (j+1) % side)), strict=True):
            exterior[cell].append(site)
    return transformed(rows + list(exterior.values()), rng)[0]


def host(model):
    graph = nx.Graph()
    for i, core in enumerate(model.cores):
        for v in core.sites:
            graph.add_edge(("c", i), ("r", model.incident[v][0]))
    return graph


def direct(model):
    costs, clean, distance = [], [], []
    for bits in product(range(2), repeat=len(model.labels.sites)):
        word = dict(zip(model.labels.sites, bits, strict=True))
        score = literal_score(model.rows, word)
        nearest = model.labels.nearest_labels(word)
        price = sum(model.labels.weights[s]*(local_word(s, word) ^ x).bit_count()
                    for s, x in nearest.items())
        costs.append(score)
        distance.append(price)
        if all(local_word(s, word) == nearest[s] for s in nearest if model.labels.weights[s] >= 4):
            clean.append(score)
    raw = model.optimum()
    prescribed = model.optimum(core_clean=True)
    assert min(costs) == literal_score(model.rows, raw.word) == raw.loss
    assert min(clean) == prescribed.loss == min(distance) == prescribed.distance
    assert raw.loss <= prescribed.loss <= 2*raw.loss
    assert raw.distance == raw.loss + 7*raw.sacrificed
    limited, deficit, blocked = model.hall_word()
    assert prescribed.loss <= limited.loss <= deficit <= blocked//3
    return len(costs)


def small_models(rng):
    words = 0
    for size in (2, 3, 4):
        for _ in range(12):
            rows, exterior = [], [[] for _ in range(size)]
            for i in range(size):
                sites = tuple(range(3*i+1, 3*i+4))
                family = rng.choice(((1, 3, 5, 7), (0, 5, 6, 7), (3, 5, 6, 7),
                                     tuple(rng.randrange(8) for _ in range(4))))
                rows.extend(forbidden(sites, x) for x in family)
                for j, v in enumerate(sites):
                    exterior[(i+j) % size].append(v)
            model = FourRowSource(transformed(rows+exterior, rng)[0])
            words += direct(model)
    isolated = FourRowSource([forbidden((1, 2, 3), x) for x in range(5)])
    assert isolated.hall_word()[0].loss == isolated.optimum().loss == 0
    return words


def blocked_chain(n):
    rows = []
    sites = [tuple(range(3*i+1, 3*i+4)) for i in range(3*n)]
    for s in sites:
        rows.extend(forbidden(s, x) for x in (1, 3, 5, 7))
    for i in range(0, len(sites), 3):
        for j, shift in ((0, 0), (1, 0), (2, 1)):
            rows.append(tuple(sites[(i+shift+d) % len(sites)][j] for d in range(3)))
    return rows


def separated_costs(rng):
    central = (1, 2, 3)
    rows = [forbidden(central, x) for x in (3, 5, 6, 7)]
    rigid = [tuple(range(3*i+4, 3*i+7)) for i in range(6)]
    for s in rigid:
        rows.extend(forbidden(s, x) for x in (1, 3, 5, 7))
    for i in range(3):
        rows.append((central[i], rigid[2*i][0], rigid[2*i+1][0]))
    for i, j in product((0, 3), (1, 2)):
        rows.append(tuple(rigid[(i+j+d) % 6][j] for d in range(3)))
    model = FourRowSource(transformed(rows, rng)[0])
    assert nx.is_connected(host(model))
    opt, legal = model.optimum(), model.optimum(True)
    assert (opt.loss, opt.distance, legal.loss, legal.distance) == (1, 8, 2, 2)
    for n in (1, 3, 11):
        model = FourRowSource(transformed(blocked_chain(n), rng)[0])
        assert nx.is_connected(host(model))
        word, deficit, blocked = model.hall_word()
        assert (word.loss, deficit, blocked, model.optimum().loss) == (n, n, 3*n, n)
    return opt.loss, opt.distance, legal.loss, legal.distance


def split_checks():
    source = contradictory_source()
    positive = [tuple(map(abs, row)) for row in source]
    rows, lift = split_source(source)
    companion, yes_lift = split_source(positive)
    scopes = lambda clauses: [tuple(sorted(map(abs, row))) for row in clauses]
    assert scopes(rows) == scopes(companion)
    mixed = FourRowSource(rows)
    assert nx.is_connected(host(mixed)) and len(rows) == 450
    assert sum(c.exclusive for c in mixed.cores) == 45
    assert mixed.hall_word()[2] == 45
    scores = []
    for bits in product(range(2), repeat=9):
        word = dict(enumerate(bits, 1))
        clones = [word[abs(v)] for row in source for v in row]
        score = literal_score(rows, lift(clones))
        assert score == literal_score(source, word)
        scores.append(score)
    assert min(scores) == 1 and literal_score(companion, yes_lift([1]*45)) == 0
    # Exhaust every incoherent split on a proper five-row source. Compare literal
    # clauses to separately counted failed directed arcs and original rows.
    tiny = [forbidden((1, 2, 3), x) for x in (0, 1, 4, 6, 7)]
    small, emit = split_source(tiny)
    min_cost = len(small)
    for clones in product(range(2), repeat=15):
        old = sum(not any(clones[3*i+j] ^ (v < 0) for j, v in enumerate(row))
                  for i, row in enumerate(tiny))
        cuts = sum(clones[3*i+j] > clones[3*((i+1) % 5)+j]
                   for i in range(5) for j in range(3))
        rounded = {j+1: int(sum(clones[j::3]) >= 3) for j in range(3)}
        cost = literal_score(small, emit(clones))
        assert cost == old+cuts and literal_score(tiny, rounded) <= old+2*cuts
        min_cost = min(min_cost, cost)
    assert min_cost == 0
    return len(scores), len(rows), 2**15, len(small)


@cache
def digit_masks(tag):
    width = 8**tag
    full = (1 << 32768) - 1
    base = ((1 << width)-1) * (full//((1 << (8*width))-1))
    return tuple(base << (width*i) for i in range(8))


@cache
def projections(dims):
    fibers = [(1 << 32768)-1]
    for tag, dim in enumerate(dims):
        one = sum(mask for i, mask in enumerate(digit_masks(tag)) if i >> dim & 1)
        fibers = [v & ~one for v in fibers] + [v & one for v in fibers]
    return fibers


def received_trace(model, rng, pivots=24, *, core_weight=4, supplied_old=None, compare_old_words=(),
                   compare_local_labels=(), require_perfect=True, site_pool=None):
    # Two distinct support choices at each of five tagged outer sites. Use
    # thirty different tuples. Every selected sequence has positive probability.
    roles = defaultdict(dict)
    for row in model.rows:
        scope = tuple(sorted(map(abs, row)))
        f = local_word(scope, {abs(v): int(v < 0) for v in row})
        for j, v in enumerate(scope):
            kind = int(model.labels.weights[scope] == core_weight)
            roles[v].setdefault(kind, []).append((scope, j, f))
    names, addresses, first_masks, rows = {}, {}, {}, []
    full = (1 << 32768)-1
    for p in range(1, pivots+1):
        if p % 2 == 1:
            sites = rng.choices(model.labels.sites if site_pool is None else site_pool, k=5)
        f = rng.randrange(1, 2**31)
        for slot, pattern in enumerate([0]+rng.sample(range(1, 32), 29)):
            tokens = [rng.choice(roles[v][pattern >> j & 1]) for j, v in enumerate(sites)]
            if slot == 0 and core_weight == 3:
                if p % 2:
                    shared_exterior = tokens
                else:
                    tokens = shared_exterior
            scopes, dims, bad = map(tuple, zip(*tokens))
            domain = full
            for j, x in enumerate(bad):
                domain &= ~digit_masks(j)[x]
            assert domain.bit_count() == 7**5
            bank = int(slot >= 15)
            signed_f = f ^ ((2**32-1) if bank else 0)
            forced = sum(v for z, v in enumerate(projections(dims)) if not (signed_f >> z & 1))
            probe = rng.randrange(32768)
            assert (forced >> probe & 1) == 1-(signed_f >> project(probe, dims) & 1)
            forced &= domain
            if slot == 0:
                first = first_masks.setdefault((scopes, bad), rng.getrandbits(32768) & domain)
            else:
                first = rng.getrandbits(32768) & domain
            optional = domain ^ forced
            for _ in range(25):
                optional &= rng.getrandbits(32768)
            pair = []
            for raw in (first, first ^ forced ^ optional):
                canonical = min(raw, raw ^ domain)
                v = names.setdefault((scopes, canonical), pivots+len(names)+1)
                addresses[v] = (scopes, canonical)
                pair.append(v if raw == canonical else -v)
            assert abs(pair[0]) != abs(pair[1])
            rows.append((p if not bank else -p, *pair))
    reused = 2*len(rows)-len(names)
    assert reused >= pivots//2
    # One literal of each joining clause is a newly named degree-one exterior.
    # The first two clauses can meet two inherited sites in different rows.
    join = max(addresses)+1
    new = join+1
    fresh_true = []
    for slot in range(30):
        left = abs(rows[60*slot][1]) if slot < 2 else new
        if slot >= 2:
            addresses[left] = None
            new += 1
        right = new
        new += 1
        addresses[right] = None
        sign = 1 if slot % 3 else -1
        rows.append((join if slot < 15 else -join, left, sign*right))
        fresh_true.append(sign*right)
    default = model.labels.nearest_labels(dict.fromkeys(model.labels.sites, 0))
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed, naming = transformed([row for block in blocks for row in block], rng)
        received = {abs(naming[v]): None if address is None else (*address, int(naming[v] < 0))
                    for v, address in addresses.items()}
        leaves = [naming[abs(v)]*(1 if v > 0 else -1) for v in fresh_true]
        scores = []
        for word, score in (model.compact_word(printed, received, old=supplied_old, fresh_true_literals=leaves),
                            complete_from_local_labels(printed, default, received, fresh_true_literals=leaves)):
            assert literal_score(printed, word) == score.failed_rows
            scores.append(score.failed_rows)
        for other in compare_old_words:
            word, score = model.compact_word(printed, received, old=other, fresh_true_literals=leaves)
            assert literal_score(printed, word) == score.failed_rows
            scores.append(score.failed_rows)
        for labels in compare_local_labels:
            word, score = complete_from_local_labels(printed, labels, received, fresh_true_literals=leaves)
            assert literal_score(printed, word) == score.failed_rows
            scores.append(score.failed_rows)
        if require_perfect:
            assert scores[0] == 0
        reports.append((len(printed), *scores))
    assert reports[0][2] == reports[1][2]
    return len(rows), reused, reports


if __name__ == "__main__":
    rng = Random(830419)
    print("Four-clause sign/gauge cases and service tests", local_checks())
    print("Brute-force complete old words and minimum consistent-label distances", small_models(rng))
    print("Paid vs core-clean loss/distance and three tight connected Hall cases", separated_costs(rng))
    print("Degree-five split (coherent words/rows, separate clone words/rows)", split_checks())
    for side in (4, 7, 12):
        model = FourRowSource(torus(side, rng))
        result, deficit, blocked = model.hall_word()
        assert not nx.check_planarity(host(model))[0] and nx.is_connected(host(model))
        assert result.loss == deficit == blocked == 0
        print("Nonplanar old Hall word", side, len(model.rows), result.loss)
        if side == 7:
            print("Five-tag received rows, reused addresses and (native rows, fitted/default loss)",
                  received_trace(model, rng))
