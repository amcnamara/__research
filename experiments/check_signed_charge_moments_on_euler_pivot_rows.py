"""Compare signed Euler rows, full native words, cut moments and conditioned Gram entries."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from check_joint_pivot_bias_and_exterior_gram import cayley_host, euler_rows, repeated_cycle
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_charge_moments_on_euler_pivot_rows import (
    ChargeMoments, EulerParitySource, pinned_printed_word, printed_word, reduce_mask, robust_remainder,
    xor_basis,
)


def sign_source(rows, pivots, odd, rng):
    """Shuffle both sorts of signs, preserving all fifteen slots of each pivot polarity."""
    present = Counter(abs(x) for row in rows for x in row if abs(x) not in pivots)
    signs = {p: rng.sample([1]*15 + [-1]*15, 30) for p in pivots}
    result = []
    parity = 0
    chosen = None
    for p, a, b in rows:
        literals = [abs(p)*signs[abs(p)].pop(), abs(a)*rng.choice((-1, 1)), abs(b)*rng.choice((-1, 1))]
        if present[abs(a)] == 2:
            chosen = len(result)
            parity ^= (1 + sum(x < 0 for x in literals)) % 2
        result.append(literals)
    if parity != odd:
        result[chosen][1] *= -1
    for row in result:
        rng.shuffle(row)
    rng.shuffle(result)
    return EulerParitySource(result, pivots)


def even_rows(rows, word):
    return [row for row in rows if sum(word[abs(x)] ^ (x < 0) for x in row) % 2 == 0]


def constructors(rng):
    rows, pivots = euler_rows(nx.complete_graph(5), rng)
    scored = printed = exceptional = 0
    for odd in (0, 1):
        source = sign_source(rows, pivots, odd, rng)
        for bits in product(range(2), repeat=len(pivots)):
            fixed = dict(zip(sorted(pivots), bits))
            for j, (_, _, p, a, b, _) in enumerate(source.tour):
                word, cost = source.word(fixed, j)
                defects = even_rows(source.rows, word)
                assert cost == len(defects) == odd and literal_score(source.rows, word) == 0
                assert all(word[v] == bit for v, bit in fixed.items())
                if odd:
                    assert set(defects[0]) == {p,a,b}
                    exceptional += 1
                scored += len(source.rows)
        for decorated in (False, True):
            blocks = print_native(source.rows, decorated)[2]
            received, gauge = transformed([r for block in blocks for r in block], rng)
            for _ in range(4):
                fixed = {abs(gauge[p]):rng.randrange(2) for p in pivots}
                physical, cost = printed_word(received, fixed)
                assert cost == odd and not literal_score(received, physical)
                assert all(physical[p] == bit for p, bit in fixed.items())
                printed += len(received)
    return scored, exceptional, printed


def even_law(rng):
    source = sign_source(*euler_rows(nx.complete_graph(5), rng), 0, rng)
    model = ChargeMoments(source)
    edges = list(model.core_index)
    private = source.private[:3]
    fillings = []
    for bits in product(range(2), repeat=len(edges)):
        word = dict(zip(edges, bits))
        for p, (first, second) in source.core.items():
            a, b, s = first
            c, d, t = second
            word[p] = word[a] ^ word[b] ^ s
            if word[p] != word[c] ^ word[d] ^ t:
                break
        else:
            for coins in product(range(2), repeat=len(private)):
                sample = word.copy()
                for (p, a, b, bit), coin in zip(private, coins):
                    sample[a], sample[b] = coin, coin ^ word[p] ^ bit
                fillings.append(sample)
    assert len(fillings) == 512
    sites = sorted(fillings[0])
    def sign(word, query):
        return 1-2*(sum(word[abs(i)] ^ (i < 0) for i in query) % 2)
    checked = 0
    for size in range(len(edges)+1):
        for subset in combinations(edges, size):
            assert model.moment(subset)*len(fillings) == sum(sign(w, subset) for w in fillings)
            checked += 1
    counts = Counter()
    for trial in range(200):
        fixed = {v:rng.randrange(2) for v in rng.sample(sites, rng.randrange(9))}
        if trial % 4 == 0:
            p, a, b, bit = private[0]
            x, y = rng.randrange(2), rng.randrange(2)
            fixed.update({p:x, a:y, b:x ^ y ^ bit ^ (trial % 8 == 0)})
        conditional = model.condition(fixed)
        restricted = [w for w in fillings if all(w[v] == x for v,x in fixed.items())]
        assert conditional.mass == Fraction(len(restricted), len(fillings))
        counts[bool(restricted)] += 1
        if not restricted:
            try:
                conditional.moment([])
            except ValueError:
                continue
            raise AssertionError("an impossible pin had a conditional law")
        for _ in range(40):
            query = [v*rng.choice((-1,1)) for v in rng.sample(sites, rng.randrange(7))]
            assert conditional.moment(query)*len(restricted) == sum(sign(w,query) for w in restricted)
            checked += 1
    assert min(counts.values()) > 0
    return len(fillings), counts[True], counts[False], checked


def native_moments(source, rng):
    model = ChargeMoments(source)
    scores = cylinders = 0
    for decorated in (False, True):
        blocks = print_native(source.rows, decorated)[2]
        printed, gauge = transformed([row for block in blocks for row in block], rng)
        section = model.native_section(decorated, gauge)
        test_prefix = {abs(gauge[p]): (gauge[p] < 0) ^ rng.randrange(2) for p in sorted(source.groups)[:2]}
        child = section.condition(test_prefix)
        assert child.mass == Fraction(1,4)
        for row in printed:
            for functional in (section, child):
                failed = sum(functional.moment(subset) for k in range(4) for subset in combinations(row,k))
                assert failed == 0
                scores += 1
        for row in rng.sample(printed, 120):
            fixed = {abs(lit):int(lit<0) for lit in row}
            assert not section.condition(fixed).mass
            total = 0
            for bits in product(range(2), repeat=3):
                branch = section.condition(dict(zip(fixed, bits)))
                total += branch.mass
                cylinders += 1
            assert total == 1
    return scores, cylinders


def expander_controls(rng):
    source = sign_source(*euler_rows(cayley_host(5),rng), 1, rng)
    model, graph = ChargeMoments(source), source.host()
    names = sorted(model.substitution)
    # Explicit signed rank-one blocks witness positivity of this finite Gram.
    features = [()] + [tuple(rng.sample(names, rng.randrange(1,5))) for _ in range(220)]
    for p in rng.sample(sorted(graph), 24):
        for a,b,_ in source.core[p]:
            for salt in ((), tuple(rng.sample(names, 2))):
                features.extend((salt + (p,), salt + (a,b), salt + (p,a,b)))
    blocks = defaultdict(list)
    for feature in features:
        mask, _ = model.character(feature)
        blocks[reduce_mask(mask, model.cut_basis)[0]].append(feature)
    representatives = {f:part[0] for part in blocks.values() for f in part}
    labels = {f:model.moment(f + rep) for f,rep in representatives.items()}
    comparisons = 0
    for j, f in enumerate(features):
        for g in features[:j+1]:
            predicted = labels[f]*labels[g] if representatives[f] == representatives[g] else 0
            assert model.moment(f+g) == predicted
            comparisons += 1
    assert any(len(set(part)) > 4 for part in blocks.values())
    trials = sum(model.moment(row) == -1 for row in source.rows)
    assert trials == len(source.rows)
    # Full-pivot directions are independent in the quotient. Compare every prefix, both values.
    pins = {}
    for j, p in enumerate(rng.sample(sorted(graph), 32)):
        for b in (0, 1):
            child = model.condition(pins | {p:b})
            assert child.mass == Fraction(1,2**(j+1))
            assert child.moment([p]) == 1-2*b
        pins[p] = rng.randrange(2)
    checks = removed = 0
    for _ in range(8):
        v = rng.choice(sorted(graph))
        marked = set(rng.sample(sorted(graph[v]), 3))
        fixed = {p:rng.randrange(2) for p in marked}
        p,a,b,bit = rng.choice(source.private)
        fixed[a] = rng.randrange(2)
        fixed[b] = fixed[a] ^ fixed.get(p, rng.randrange(2)) ^ bit
        marked.add(p)
        core = rng.choice(list(source.edges))
        fixed[core] = rng.randrange(2)
        marked.update(source.edges[core])
        rest, audit = robust_remainder(graph, marked)
        assert audit and all(after <= before for _,before,after in audit)
        assert nx.edge_connectivity(graph.subgraph(rest)) >= 3
        assert nx.cut_size(graph, rest) <= 4*len(marked)
        removed += len(audit)
        child = model.condition(fixed)
        assert child.mass
        good = [v for v in rest if set(graph[v]) <= rest]
        probes = []
        for p in rng.sample(good, 6):
            probes.extend(abs(x) for _,a,b in source.groups[p] for x in (a,b))
            u,v,_ = source.core[p][0]
            assert child.moment([u,v]) == child.moment([p]) == 0
        probes = rng.sample(sorted(set(probes)), 64)
        for a in probes:
            assert child.moment([a]) == 0
        for a,b in combinations(probes,2):
            assert child.moment([a,b]) == 0
            checks += 1
    return len(graph), comparisons, trials, len(pins), removed, checks


def switched_laws(rng):
    source = sign_source(*euler_rows(nx.complete_graph(5), rng), 1, rng)
    model = ChargeMoments(source)
    edges = sorted(source.edges)
    private = source.private[:2]
    true = []
    perfect = []
    for bits in product(range(2), repeat=len(edges)):
        raw = dict(zip(edges,bits))
        defects = []
        for p, ((a,b,first),(c,d,second)) in source.core.items():
            raw[p] = raw[a] ^ raw[b] ^ first
            if raw[p] ^ raw[c] ^ raw[d] != second:
                defects.append(p)
        if len(defects) != 1:
            continue
        defect = defects[0]
        for coins in product(range(2), repeat=len(private)):
            word = raw.copy()
            for (p, a, b, phase),coin in zip(private, coins):
                word[a], word[b] = coin, coin ^ word[p] ^ phase
            true.append((defect,word))
            mid = source.middle[defect]
            if word[abs(mid)] ^ (mid < 0):
                perfect.append((defect,word))
    assert len(true) == 1280 and len(perfect) == 640
    assert len(set(Counter(v for v,_ in perfect).values())) == 1
    stars = [(p, *second[:2]) for p, (_,second) in source.core.items()]
    address_lists = [((), a) for a in stars]
    address_lists.extend((a, tuple(dict.fromkeys(a+b))) for a,b in combinations(stars,2))
    address_lists.extend((stars[0][:i], tuple(dict.fromkeys(stars[0] + (p,a,b))))
                         for i in (0,1,2) for p,a,b,_ in private)
    joint_atoms = conditional_atoms = detected = 0
    for prefix, all_names in address_lists:
        ideal = {}
        empirical = Counter(tuple(w[i] for i in all_names) for _,w in true)
        for bits in product(range(2), repeat=len(all_names)):
            child = model.condition(dict(zip(all_names,bits)))
            ideal[bits] = child.mass
            sensitive = child.sensitive.bit_count()
            if child.mass:
                assert Fraction(empirical[bits],len(true)) == child.mass*Fraction(5-sensitive,5)
            joint_atoms += 1
        assert sum(ideal.values()) == 1
        assert sum(abs(p-Fraction(empirical[x],len(true))) for x,p in ideal.items()) == Fraction(2*sensitive,5)
        for bits in product(range(2), repeat=len(prefix)):
            prior = model.condition(dict(zip(prefix,bits)))
            if not prior.mass:
                continue
            cells = [x for x in ideal if x[:len(prefix)] == bits]
            den = sum(empirical[x] for x in cells)
            distance = sum(abs(ideal[x]/prior.mass-Fraction(empirical[x],den)) for x in cells)/2
            count = prior.sensitive.bit_count()
            assert distance == Fraction(sensitive-count, 5-count)
            conditional_atoms += 1
    for size in range(1,6):
        tagged = set(list(source.core)[:size])
        for sample in (true,perfect):
            alarms = 0
            for defect,w in sample:
                event = any((w[p]^w[c]^w[d]) != rhs for p in tagged
                            for _,(c,d,rhs) in (source.core[p],))
                assert event == (defect in tagged)
                alarms += event
            assert Fraction(alarms,len(sample)) == Fraction(size,5)
            detected += len(sample)
    scored = 0
    for j in range(50):
        y = perfect[rng.randrange(len(perfect))][1]
        fixed = {u:y[u] if j%2 else rng.randrange(2) for u in rng.sample(sorted(y), j%10)}
        size, word, defect = model.perfect_sector(fixed,rng)
        exact = sum(all(w[k] == x for k,x in fixed.items()) for _,w in perfect)
        assert size == exact << (len(source.private)-len(private))
        if size:
            assert all(word[k] == x for k,x in fixed.items())
            assert literal_score(source.rows,word) == 0 and len(even_rows(source.rows,word)) == 1
            assert word[abs(source.middle[defect])] ^ (source.middle[defect] < 0)
            scored += len(source.rows)
    assert model.perfect_sector({},rng)[0] == 5 << 145
    return len(true), len(perfect), joint_atoms, conditional_atoms, detected, scored


def split_ranks(rng):
    source = sign_source(*euler_rows(nx.complete_graph(5), rng), 1, rng)
    model, graph = ChargeMoments(source), source.split_host()
    assert nx.edge_connectivity(graph) == 3
    edges = list(graph.edges(data=True))
    quotients = [reduce_mask(model.character([datum["name"]])[0], model.cut_basis)[0] for _,_,datum in edges]
    assert all(d == 3 for _,d in graph.degree())
    for v, datum in graph.nodes(data=True):
        at = [d["name"] for _,_,d in graph.edges(v,data=True)]
        assert model.moment(at) == 1-2*datum["charge"]
    for mask in range(1 << len(edges)):
        components = [{v} for v in graph]
        cols = []
        for j, (i,k,_) in enumerate(edges):
            if mask >> j & 1:
                cols.append(quotients[j])
            else:
                left = next(c for c in components if i in c)
                right = next(c for c in components if k in c)
                if left is not right:
                    components.remove(right)
                    left.update(right)
        rank = len(xor_basis(cols)[0])
        assert len(cols)+1-len(components) == rank and len(cols) <= 3*rank
    return len(graph), len(edges), 1 << len(edges)


def clamped_words(rng):
    source = sign_source(*euler_rows(nx.complete_graph(5),rng), 1, rng)
    scores = attempts = forced_zero = 0
    for decorated in (False,True):
        literal = [r for block in print_native(source.rows,decorated)[2] for r in block]
        received, names = transformed(literal,rng)
        rows, mode, gauge = recover_printed_junctions(received)
        pivots = {abs(names[p]) for p in source.groups}
        canonical = EulerParitySource(rows, {p for p,actual in gauge.items() if abs(actual) in pivots})
        section = ChargeMoments(canonical).native_section(mode,gauge)
        for j in range(16):
            fixed = {}
            for v in rng.sample(list(section.substitution), 5+j%7):
                children = [section.condition(fixed | {v:b}).mass for b in (0,1)]
                assert sum(children) == section.condition(fixed).mass
                allowed = [b for b,mass in enumerate(children) if mass]
                fixed[v] = rng.choice(allowed)
            word, defect = pinned_printed_word(received,fixed,pivots)
            assert defect in canonical.groups and all(word[v] == bit for v,bit in fixed.items())
            assert literal_score(received,word) == 0
            scores += len(received)
            attempts += 1
            if j < 4:
                mass, other, _ = section.perfect_sector(fixed,rng)
                assert mass > 0 and literal_score(received,other) == 0
                assert all(other[k] == x for k,x in fixed.items())
                scores += len(received)
        anchor = max(section.old_substitution)+1
        impossible = {abs(gauge[anchor]):1 ^ (gauge[anchor] < 0)}
        assert section.condition(impossible).mass == 0 and section.extend(impossible) is None
        forced_zero += 1
    return attempts, scores, forced_zero


def synchronized(rng):
    counted = checks = 0
    for q in (5, 8, 13, 32):
        groups = repeated_cycle(q)
        fresh = 3*q+1
        for p, group in groups.items():
            for j in range(2,30):
                group.append((p if j<15 else -p, fresh, fresh+1))
                fresh += 2
        rows = [r for group in groups.values() for r in group]
        for odd in (0,1):
            source = sign_source(rows, set(groups), odd, rng)
            links = source.synchronized_pairs()
            assert len(links) == q and sum(t for _,_,t in links) % 2 == odd
            for j, (first, second, phase) in enumerate(links):
                assert second == links[(j+1) % q][0]
                assert len(set(first+second)) == 4
                # Both original cubic equations imply the same fourth moment in all local assignments.
                visit, other = source.tour[j], source.tour[j+q]
                for bits in product(range(2), repeat=5):
                    word = dict(zip(first+second+(abs(visit[2]),), bits))
                    meets = all(word[u]^word[v]^word[abs(p)] == rhs for u,v,p,_,_,rhs in (visit,other))
                    if meets:
                        assert sum(word[v] for v in first+second) % 2 == phase
                    checks += 1
            for _ in range(4):
                word, count = source.word({p:rng.randrange(2) for p in groups})
                assert count == odd and literal_score(source.rows,word) == 0
                counted += len(source.rows)
    return checks, counted


def main():
    rng = Random(943220261129)
    print("Old row scores, positioned defects, received physical rows", constructors(rng), flush=True)
    print("Ground fillings, viable/impossible prefixes, exact Fourier tests", even_law(rng), flush=True)
    source = sign_source(*euler_rows(nx.complete_graph(5),rng), 1, rng)
    print("Native zero clause means and full named cylinders", native_moments(source, rng), flush=True)
    print("Host vertices, Gram cells, odd rows, rare pins, peels, exterior pairs", expander_controls(rng), flush=True)
    print("Synchronized two-feature local valuations and actual source rows", synchronized(rng), flush=True)
    print("Switched/perfect fillings, joint/conditional masses, readouts and counted rows", switched_laws(rng), flush=True)
    print("Cubic visit vertices, labeled edges and cographic subset ranks", split_ranks(rng), flush=True)
    print("Clamped received words, full original physical rows and impossible anchors", clamped_words(rng), flush=True)


if __name__ == "__main__":
    main()
