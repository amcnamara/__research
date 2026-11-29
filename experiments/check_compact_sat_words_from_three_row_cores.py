"""Check the six signed occurrences of a core, the ownership gaps and compact readouts."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random

import networkx as nx

from check_compact_sat_words_from_four_row_cores import digit_masks, projections, received_trace
from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compact_sat_words_from_four_row_cores import forbidden
from compact_sat_words_from_three_row_cores import Ports, ThreeRowSource, mode_rows, six_occurrence_split
from odd_right_labels_for_conditioned_folded_sat_queries import local_word


def local_tables():
    pairs = list(combinations(range(6), 2))
    permutations_used = {sum(1 << pairs.index(p) for p in {tuple(sorted((i, j)))
                         for i, j in enumerate(order)}) for order in permutations(range(6))
                         if all(i != j for i, j in enumerate(order))}
    totals = Counter()
    for bad in combinations_with_replacement(range(8), 3):
        legal = [x for x in range(8) if x not in bad]
        for signs in product(range(2), repeat=6):
            core = Ports.read(range(3), legal, range(6), signs)
            good = sum(1 << p for p, (i, j) in enumerate(pairs)
                       if any(mask >> i & mask >> j & 1 for mask in core.active_masks))
            badgraph = nx.Graph()
            badgraph.add_nodes_from(range(6))
            badgraph.add_edges_from(pair for p, pair in enumerate(pairs) if not (good >> p & 1))
            matroid = all(badgraph.subgraph(c).number_of_edges() == len(c)*(len(c)-1)//2
                          for c in nx.connected_components(badgraph))
            assert nx.is_bipartite(badgraph) and matroid == (len(core.safe_pairs) == 3)
            fractional = any(p & good == p for p in permutations_used)
            assert fractional == (max(dict(badgraph.degree()).values()) != 5)
            totals[len(core.safe_pairs), fractional] += 1
    assert totals == {(3, True): 4872, (2, True): 2160, (1, True): 600, (1, False): 48}
    return totals


def torus(side, constrained, rng):
    exteriors = defaultdict(list)
    clauses = []
    for i, j in product(range(side), repeat=2):
        start = 3*(side*i+j)+1
        sites = tuple(range(start, start+3))
        bad = (0, 1, 2) if constrained else rng.sample((0, 3, 5, 6), 3)
        clauses.extend(forbidden(sites, x) for x in bad)
        layers = (((i, j), (i+1, j), (i, j+1)), ((i+2, j+1), (i-1, j), (i, j-1)))
        for layer, targets in enumerate(layers):
            for v, (x, y) in zip(sites, targets, strict=True):
                sign = (1 if layer else -1) if constrained else rng.choice((-1, 1))
                exteriors[layer, x % side, y % side].append(sign*v)
    return transformed(clauses+list(exteriors.values()), rng)[0]


def source_graph(model):
    graph = nx.Graph()
    for i, core in enumerate(model.cores):
        graph.add_edges_from((("core", i), ("row", r)) for r in core.row_ids)
    return graph


def owner_dp(model):
    """Exhaust all jointly legal options for each core, keeping the covered row sets."""
    states = {0}
    for core in model.cores:
        options = {0}
        for mask in core.active_masks:
            rows = {r for j, r in enumerate(core.row_ids) if mask >> j & 1}
            options.update(1 << r for r in rows)
            options.update((1 << r) | (1 << s) for r, s in combinations(rows, 2))
        states = {a | b for a in states for b in options}
    return max(x.bit_count() for x in states)


def small_checks(rng):
    count = 0
    for n in (2, 3, 4):
        for _ in range(12):
            rows, exterior = [], [[] for _ in range(2*n)]
            for i in range(n):
                sites = tuple(range(3*i+1, 3*i+4))
                rows.extend(forbidden(sites, rng.randrange(8)) for _ in range(3))
                for j, v in enumerate(sites):
                    for layer in (0, 1):
                        exterior[layer*n+(i+j+layer*j) % n].append(rng.choice((-v, v)))
            # A same-core exterior would promote its support to multiplicity four.
            if any(len({(abs(x)-1)//3 for x in row}) < 2 for row in exterior):
                continue
            model = ThreeRowSource(transformed(rows+exterior, rng)[0])
            exact = model.exact_owners()
            assert len(exact.owners) == owner_dp(model)
            assert literal_score(model.rows, exact.word) == exact.loss
            count += 1
    assert count >= 24
    return count


def special_cycle(k):
    cores = [tuple(range(3*i+1, 3*i+4)) for i in range(3*k)]
    rows = [row for s in cores for row in mode_rows(*s)]
    for i in range(k):
        t = 3*i
        rows.append(tuple(cores[t+j][0] for j in range(3)))
        rows.append((-cores[t][0], -cores[t+1][0], -cores[(t+5) % (3*k)][0]))
        for p in (0, 3, 5, 6):
            rows.append(tuple(cores[t+j][1+(p >> j & 1)] for j in range(3)))

    def readout(alternate):
        word = {}
        for i, s in enumerate(cores):
            rare = int(i % 3 == 0 and (not alternate or i//3 % 2 == 1))
            word.update(zip(s, (rare, 1-rare, 1-rare), strict=True))
        return word
    return tuple(rows), readout(False), readout(True)


def fixed_owners(model, word):
    graph = nx.Graph()
    left = set()
    for i, core in enumerate(model.cores):
        mask = core.active_masks[core.legal.index(local_word(core.sites, word))]
        for j, r in enumerate(core.row_ids):
            if mask >> j & 1:
                for slot in (2*i, 2*i+1):
                    graph.add_edge(slot, -r-1)
                    left.add(slot)
    return len(nx.bipartite.maximum_matching(graph, top_nodes=left))//2


def named_opposite_prices(model, honest, quota, rng, pivots=12):
    policies = [model.labels.nearest_labels(w) for w in (honest, quota)]
    incident = defaultdict(list)
    for row in model.rows:
        s = tuple(sorted(map(abs, row)))
        bad = local_word(s, {abs(v): int(v < 0) for v in row})
        for j, v in enumerate(s):
            token = (s, j, bad)
            incident[v].append(token)
    def qbit(token):
        s, j, _ = token
        return policies[1][s] >> j & 1
    mixed = [v for v, tokens in incident.items() if {qbit(t) for t in tokens} == {0, 1}]
    assert mixed
    addresses, rows = {}, []
    full = (1 << 32768)-1
    f = sum(1 << z for z in range(32) if z % 2 == 0)
    for p in range(1, pivots+1):
        first_site = rng.choice(mixed)
        sites = rng.choices(model.labels.sites, k=4)
        # Different scope tuples in all thirty slots. The first tagged site's
        # quota projection varies and the remaining four tags encode a 4-bit index.
        banks = [rng.choice([t for t in incident[first_site] if qbit(t) == bank]) for bank in (0, 1)]
        pairs = [rng.sample(list(dict((t[0], t) for t in incident[v]).values()), 2) for v in sites]
        seen = set()
        for slot in range(30):
            bank, pattern = divmod(slot, 15)
            tokens = [banks[bank]]+[pair[pattern >> j & 1] for j, pair in enumerate(pairs)]
            scopes, dims, bad = map(tuple, zip(*tokens))
            assert scopes not in seen
            seen.add(scopes)
            domain = full
            for i, x in enumerate(bad):
                domain &= ~digit_masks(i)[x]
            signed = f ^ ((2**32-1) if bank else 0)
            forced = sum(v for z, v in enumerate(projections(dims)) if not (signed >> z & 1)) & domain
            q = sum(policies[1][s] << (3*i) for i, s in enumerate(scopes))
            assert (domain >> q & 1) and not (forced >> q & 1)
            first = rng.getrandbits(32768) & domain & ~(1 << q)
            optional = (domain ^ forced) & ~(1 << q)
            for _ in range(25):
                optional &= rng.getrandbits(32768)
            right = []
            for j, raw in enumerate((first, first ^ forced ^ optional)):
                canonical = min(raw, domain ^ raw)
                site = pivots+2*len(rows)+j+1
                addresses[site] = scopes, canonical
                right.append(site if canonical == raw else -site)
            assert addresses[abs(right[0])] != addresses[abs(right[1])]
            rows.append((p if not bank else -p, *right))
    assert len(set(addresses.values())) == len(addresses)
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printout, naming = transformed([r for block in blocks for r in block], rng)
        received = {abs(naming[v]): (*a, int(naming[v] < 0)) for v, a in addresses.items()}
        measured = []
        for w in (honest, quota):
            full_word, price = model.compact_word(printout, received, old=w)
            assert literal_score(printout, full_word) == price.failed_rows
            measured.append(price.failed_rows)
        assert measured == [0, 15*pivots]
        reports.append((len(printout), *measured))
    return reports


def fractional_tutte(k):
    # A cubic root with three disjoint K4 lobes, subdividing one edge in each.
    host = nx.Graph()
    for j in range(3):
        a, b, c, d, tip = range(5*j+1, 5*j+6)
        host.add_edges_from(pair for pair in combinations((a,b,c,d), 2) if pair != (a,b))
        host.add_edges_from(((a,tip),(b,tip),(tip,0)))
    matching = {frozenset(e) for e in nx.max_weight_matching(host, maxcardinality=True)}
    free = sorted(set(host) - set().union(*matching))
    e, f = [frozenset((v, min(host[v]))) for v in free]
    chosen = matching | {e}
    cover = chosen | {f}
    assert len(matching) == 7 and len(cover) == 9 and set(dict(host.degree()).values()) == {3}
    rows, word, near = [], {}, {}
    reserved, remaining = [], []
    for cell in range(k):
        incidence = defaultdict(list)
        others = []
        for i, edge in enumerate(host.edges):
            base = 3*(24*cell+i)+1
            s = tuple(range(base, base+3))
            rows.extend(mode_rows(*s))
            key = frozenset(edge)
            if key in chosen:
                reserved.extend((s[1], s[1], s[2], s[2]))
            elif key == f:
                others.insert(0, s)
            else:
                others.append(s)
            for target, active in ((word, cover), (near, chosen)):
                bit = int(key in active)
                target.update(zip(s, (bit, 1-bit, 1-bit), strict=True))
            for v in edge:
                incidence[v].append(base)
        rows.extend(tuple(vs) for vs in incidence.values())
        remaining.extend(others)
    for i, a in enumerate(remaining):
        b = remaining[(i+1) % len(remaining)]
        for j in (1, 2):
            rows.append((a[j], b[j], reserved[2*i+j-1]))
    model = ThreeRowSource(rows)
    assert nx.is_connected(source_graph(model)) and literal_score(rows, word) == 0
    assert literal_score(rows, near) == k and fixed_owners(model, near) == 47*k
    return len(rows), len(matching), fixed_owners(model, word), 47*k


def split_control(two_rare):
    rows = contradictory_source()
    printed, lift = six_occurrence_split(rows, two_rare=two_rare)
    positive, yes = six_occurrence_split([tuple(map(abs, r)) for r in rows], two_rare=two_rare)
    scopes = lambda rs: [tuple(sorted(map(abs, r))) for r in rs]
    assert scopes(printed) == scopes(positive)
    model = ThreeRowSource(printed)
    assert len(printed) == 675 and set(model.labels.weights.values()) == {1, 3}
    assert len(model.cores) == 135 and nx.is_connected(source_graph(model))
    expected = [2, 4] if two_rare else [1, 5]
    if two_rare:
        companion = ThreeRowSource(positive)
        assert model.outside == companion.outside and all(min(row)>0 for row in model.outside)
    for c in model.cores:
        maximal = sorted({x for x in c.active_masks if not any(x != y and x & y == x for y in c.active_masks)},
                         key=int.bit_count)
        assert list(map(int.bit_count, maximal)) == expected and maximal[0] ^ maximal[1] == 63
    least = len(printed)
    for bits in product(range(2), repeat=9):
        word = dict(enumerate(bits, 1))
        clones = [word[abs(v)] for r in rows for v in r]
        actual = literal_score(printed, lift(clones))
        assert actual == literal_score(rows, word)
        least = min(least, actual)
    assert least == 1 and literal_score(positive, yes([1]*45)) == 0
    tiny = [forbidden((1, 2, 3), x) for x in (0, 1, 4, 6, 7)]
    clauses, emit = six_occurrence_split(tiny, two_rare=two_rare)
    for bits in product(range(2), repeat=15):
        old = sum(not any(bits[3*i+j] ^ (v < 0) for j, v in enumerate(row)) for i,row in enumerate(tiny))
        arcs = sum(bits[3*i+j] > bits[3*((i+1) % 5)+j] for i,j in product(range(5),range(3)))
        assert literal_score(clauses, emit(bits)) == old+arcs
    return len(printed), least, len(clauses), 2**15


def literal_guards():
    checked = 0
    for two_rare in (False, True):
        internal = mode_rows(1, 2, 3)+mode_rows(4, 5, 6)
        guard = ((2, 3, 4), (2, 3, 5) if two_rare else (-1, 2, -4))
        for x, y in product(range(2), repeat=2):
            scores = []
            for bits in product(range(2), repeat=6):
                word = dict(enumerate((*bits, x, y), 1))
                scores.append(literal_score(internal+guard+((-7, 8, 1),), word))
                checked += 1
            assert min(scores) == int(x > y)
    assert 2*299**300 < 300**300 and 100000000 < 97999*2**10
    return checked


if __name__ == "__main__":
    rng = Random(871621)
    print("Signed site-pair bases and rational one-third eligibility", local_tables())
    print("Independent row-mask ownership optimizations", small_checks(rng))
    for side in (5, 7, 11):
        for constrained in (False, True):
            model = ThreeRowSource(torus(side, constrained, rng))
            fit = model.robust_word()
            assert not nx.check_planarity(source_graph(model))[0]
            assert fit.loss == 0 and len(fit.owners) == 2*side**2
            assert all(len(c.safe_pairs) == (1 if constrained else 3) for c in model.cores)
            print("Nonplanar flow", side, constrained, len(model.rows), fit.loss)
            if side == 7 and constrained:
                print("Complete native flow words", received_trace(model, rng, core_weight=3))
    for k in (1, 2, 3, 8, 17):
        rows, honest, quota = special_cycle(k)
        model = ThreeRowSource(rows)
        assert nx.is_connected(source_graph(model)) and literal_score(rows, honest) == 0
        assert literal_score(rows, quota) == (k+1)//2
        assert fixed_owners(model, quota) == 6*k-(k+1)//2
        if k <= 2:
            assert owner_dp(model) == len(model.exact_owners().owners) == 6*k-(k+1)//2
        if k == 8:
            print("Same signed five-tag traces at the honest and quota points",
                  named_opposite_prices(model, honest, quota, rng))
    print("Uniform fractional and nonintegral rare-row control", [fractional_tutte(k) for k in (1,4,9)])
    print("Literal private guards and native collision cutoff", literal_guards())
    for two_rare in (False, True):
        print("Homogeneous source lift, old minima and inconsistent clone controls", two_rare, split_control(two_rare))
