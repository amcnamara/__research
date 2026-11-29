"""Reconstruct literal parents and audit crossing budgets and online component restrictions."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from random import Random

from check_quiet_clone_flips import canonical
from check_split_expander_inlet_histories import topology
from matched_cell_renewals_in_the_split_walk import MatchedCells
from repairing_printed_failed_clauses import failed
from transmission_ancestry_in_the_native_split_walk import LabelledRepair, TransmissionGraph, extend_ancestry


def search_graph(k, arcs):
    neighbors = [[] for _ in range(k)]
    for i, j in arcs:
        neighbors[i].append(j)
    reach = []
    for i in range(k):
        seen = {i}
        todo = [i]
        while todo:
            for j in neighbors[todo.pop()]:
                if j not in seen:
                    todo.append(j)
                    seen.add(j)
        reach.append(seen)
    parts = [frozenset(j for j in reach[i] if i in reach[j]) for i in range(k)]
    return reach, parts


def component_checks():
    k = 4
    arcs = [(i, j) for i in range(k) for j in range(k) if i != j]
    edge_bit = {e: 1 << a for a, e in enumerate(arcs)}
    graphs, sizes = [], []
    for mask in range(1 << len(arcs)):
        edges = [e for e in arcs if mask & edge_bit[e]]
        reach, parts = search_graph(k, edges)
        graphs.append((reach, parts))
        sizes.append(max(map(len, parts)))
    tested = denied = 0
    for mask, (reach, _) in enumerate(graphs):
        for bound in range(sizes[mask], k+1):
            g = TransmissionGraph(k, bound)
            for e in arcs:
                if mask & edge_bit[e]:
                    assert g.admit(*e)
            assert g.reach == [sum(1 << j for j in row) for row in reach]
            for e in arcs:
                admissible = sizes[mask | edge_bit[e]] <= bound
                assert g.eligible(*e) == admissible
                tested += 1
                denied += not admissible
    walks = lineage_bounds = 0
    for sequence in product(range(k), repeat=7):
        mask = 0
        history = (1 << sequence[0],)
        for a, b in zip(sequence, sequence[1:]):
            if a != b:
                mask |= edge_bit[a, b]
            for cap in range(max(v.bit_count() for v in history), k+1):
                permitted = extend_ancestry(history, b, cap)
                assert (permitted is not None) == (sizes[mask] <= cap)
                lineage_bounds += 1
            history = extend_ancestry(history, b, k)
        parts = graphs[mask][1]
        compressed = [parts[s] for i, s in enumerate(sequence) if not i or parts[s] != parts[sequence[i-1]]]
        assert len(set(compressed)) == len(compressed)
        assert history == tuple(sum(1 << j for j in part) for part in compressed)
        # At least one of four chronological blocks lies inside a single component.
        cuts = (0, 1, 3, 4, 6)
        assert any(all(parts[s] == parts[sequence[a]] for s in sequence[a:b+1])
                   for a, b in zip(cuts, cuts[1:]))
        walks += 1
    return len(graphs), tested, denied, walks, lineage_bounds


def envelope_checks():
    # Exact relaxation: moving one or more times within a block is allowed everywhere.
    k = 3
    ntests = nontrivial = 0
    for num, denom in ((1, 3), (1, 2), (3, 4)):
        p = F(num, denom)
        mass = Counter({(0,)*k: 1})
        union = [F(1)]+[F(0)]*6
        for b in range(1, 19):
            nxt = Counter()
            for before, weight in mass.items():
                for reset in range(1 << k):
                    after = tuple(min(a + (2*((reset >> i) & 1) if i == j else 1)
                                      for i, a in enumerate(before)) for j in range(k))
                    n = reset.bit_count()
                    nxt[after] += weight*num**n*(denom-num)**(k-n)
            mass = nxt
            union = [(1-p)*v + sum(union[j-l]*(k-1)**l for l in range(1, j+1))
                     for j, v in enumerate(union)]
            for h in range(len(union)):
                actual = F(sum(w for v, w in mass.items() if min(v) <= h), denom**(k*b))
                bound = k*sum(union[:h+1])
                assert actual <= bound
                nontrivial += bound < 1
                ntests += 1
    p = F(1, 2**307)
    z = p/12
    assert MatchedCells.reset_floor() > p
    assert 1-p+3*z/(1-3*z) <= 1-2*p/3
    assert 12/p < (sum(F(1, factorial(j)) for j in range(8)))**216
    assert F(216, 1024) < F(1, 3)
    # e^(1/3) < 7/5 and the tilted arrow-exploration bound.
    terms = tuple(F(1, 3**j*factorial(j)) for j in range(7))
    assert sum(terms[:6])+terms[6]/(1-F(1, 21)) < F(7, 5)
    assert F(4, 5)*(1+F(2, 7)/4)**3 == F(675, 686)
    return ntests, nontrivial


def literal_controls():
    rows = steps = holds = parents = intercell = prices = 0
    rng = Random(693402)
    for k in (4, 7, 16):
        model, _, _ = topology(k, 931+k)
        cells = MatchedCells(model, k)
        dirs = {}
        for j in range(8*k, 16*k, 2):
            tail, b, c = model.effective[j]
            src, dst = cells.cell[-tail-1], cells.cell[b-1]
            assert cells.cell[c-1] == dst
            if src != dst:
                dirs[j] = src, dst
        assert len(dirs) == 3*k
        assert set(Counter(a for a, _ in dirs.values()).values()) == {3}
        assert set(Counter(b for _, b in dirs.values()).values()) == {3}
        for limit, hop, lineage in ((k, None, None), (1, None, None), (2, 1, None),
                                    (k, 0, None), (k, None, 1), (k, None, 2)):
            word = [rng.randrange(2) for _ in range(model.sites)]
            r = LabelledRepair(model, word, k, component_limit=limit, hop_limit=hop, lineage_limit=lineage)
            history = [(cells.cell[i],) if cells.core[i] and bit else ()
                       for i, bit in enumerate(word[:model.clones])]
            seen = set()
            for tick in range(320):
                bad = [i for i, row in enumerate(model.printed) if failed(row, word)]
                if tick % 40 == 0:
                    forbidden = 0
                    for idx in bad:
                        j = model.packet[idx]
                        if not 8*k <= j < 16*k:
                            continue
                        tail, first, _ = model.printed[idx]
                        p = -tail-1
                        src, dst = cells.cell[p], cells.cell[first-1]
                        if src == dst:
                            continue
                        path = history[p]+(dst,)
                        _, aggregate = search_graph(k, seen | {(src, dst)})
                        _, own = search_graph(k, zip(path, path[1:]))
                        reject = (max(map(len, aggregate)) > limit or hop is not None and len(path)-1 > hop
                                  or lineage is not None and max(map(len, own)) > lineage)
                        forbidden += 2*reject
                    counted = sum(2 for j in r.failed if j in r.crossings and r.inherit(*r.crossings[j]) is None)
                    assert counted == forbidden
                    total = 3*len(bad)
                    assert F(total-counted, total)*F(1, total-forbidden) == F(1, total)
                    prices += 1
                idx = rng.choice(bad)
                j, mark = model.packet[idx], rng.randrange(3)
                assert {model.packet[i] for i in bad} == set(r.failed)
                v = abs(model.printed[idx][mark])-1
                blocked = False
                if v < model.clones and cells.core[v]:
                    if word[v]:
                        history[v] = ()
                    else:
                        row = model.printed[idx]
                        p = -row[0]-1
                        assert p >= 0 and history[p] and word[p]
                        source, target = cells.cell[p], cells.cell[v]
                        path = history[p]
                        parents += 1
                        if source != target:
                            path = path+(target,)
                            proposal = seen | {(source, target)}
                            _, components = search_graph(k, proposal)
                            blocked = max(map(len, components)) > limit or hop is not None and len(path)-1 > hop
                            if lineage is not None:
                                _, own = search_graph(k, zip(path, path[1:]))
                                blocked |= max(map(len, own)) > lineage
                            if not blocked:
                                seen = proposal
                            intercell += 1
                        if not blocked:
                            history[v] = path
                if not blocked:
                    word[v] ^= 1
                old = r.vetoes
                r.update(j, mark)
                assert r.vetoes == old+blocked and r.full_word() == word
                assert r.flow.allowed == seen and r.age == [len(path)-1 for path in history]
                if r.parts is not None and v < model.clones and history[v]:
                    path = history[v]
                    _, own = search_graph(k, zip(path, path[1:]))
                    parts = [own[t] for j, t in enumerate(path) if not j or own[t] != own[path[j-1]]]
                    assert r.parts[v] == tuple(sum(1 << cell for cell in part) for part in parts)
                steps += 1
                holds += blocked
                rows += len(model.printed)
    return steps, parents, intercell, holds, rows, prices


def perfect_words():
    completed, steps, vetoes, native = [], 0, 0, 0
    for k in (4, 8, 16):
        model, _, _ = topology(k, 3100+k)
        for limit, hops, lineage in ((1, None, None), (2, None, None), (None, 4, None),
                                     (None, None, 1), (None, None, 2)):
            process = LabelledRepair(model, canonical(model, k), k, component_limit=limit,
                                     hop_limit=hops, lineage_limit=lineage)
            report = process.run(Random(41286+k), 1000000)
            final = process.full_word()
            assert report.loss == 0 and not any(failed(row, final) for row in model.printed)
            assert all(age == -1 for age in process.age)
            _, cs = search_graph(k, process.flow.allowed)
            assert limit is None or max(map(len, cs)) <= limit
            assert hops is None or report.greatest_hop_count <= hops
            if lineage is not None:
                assert max(map(len, cs)) == k
            completed.append((k, limit, hops, lineage, report.steps, report.vetoes))
            steps += report.steps
            vetoes += report.vetoes
            native += len(model.printed)
    return completed, (steps, vetoes, native)


def honest_histories():
    observations = []
    for k in (8, 16, 32, 64):
        model, _, _ = topology(k, 3100+k)
        r = LabelledRepair(model, canonical(model, k), k, lineage_limit=k)
        rng = Random(41286+k)
        for budget in (64*k, 512*k, 2048*k):
            report = r.run(rng, budget)
            assert not report.vetoes and report.loss == model.physical_choices(r.full_word())[0]
            sizes = [max(v.bit_count() for v in parts) for parts in r.parts if parts]
            _, full = search_graph(k, r.flow.allowed)
            observations.append((k, report.steps, report.loss, min(sizes), max(sizes), max(map(len, full))))
    return observations


def priced_passes():
    result = []
    for k in (4, 8, 16):
        model, _, _ = topology(k, 3100+k)
        for limit in (1, 2):
            process = LabelledRepair(model, canonical(model, k), k, lineage_limit=limit)
            passed, steps, factors = process.priced_pass(Random(82381+k), F(k, 2), 1000000)
            assert passed and model.physical_choices(process.full_word())[0] < F(k, 2)
            numerator = prod(x**n for (x, _), n in factors.items())
            denominator = prod(y**n for (_, y), n in factors.items())
            floor = denominator.bit_length()-numerator.bit_length()
            floor -= denominator < numerator << floor
            assert numerator << floor <= denominator < numerator << (floor+1)
            result.append((k, limit, steps, floor))
    return result


if __name__ == "__main__":
    print("four-cell directed graphs, arc budgets, rejections, chronological paths and lineage caps",
          component_checks(), flush=True)
    print("exact reset-envelope comparisons and nontrivial upper bounds", envelope_checks(), flush=True)
    print("original steps, literal births, crossing choices, informed holds, printed rows and prices",
          literal_controls(), flush=True)
    print("finite perfect words and total registered choices, vetoes and final rows", perfect_words(), flush=True)
    print("uncapped snapshots: k, steps, loss, smallest/largest individual component, largest aggregate component",
          honest_histories(), flush=True)
    print("eligible native passes: k, individual cap, registered steps, floor of negative log2 weight",
          priced_passes(), flush=True)
