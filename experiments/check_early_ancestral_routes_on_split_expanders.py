"""Trace planted routes through actually failed padded rows and check the matching surgery."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import factorial
from random import Random

from check_quiet_clone_flips import canonical
from early_ancestral_routes_on_split_expanders import ExternalLanes, plant_return
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from repairing_printed_failed_clauses import failed
from transmission_ancestry_in_the_native_split_walk import LabelledRepair
from walking_after_mandatory_occurrence_splitting import SplitRows


def literal_route(model, k, initial, route, cap=None):
    proc = LabelledRepair(model, initial, k, lineage_limit=cap)
    protected = set(route.cells)
    local_lines = {i: (proc.cells.cell[i],) for i, bit in enumerate(proc.state.bits)
                   if bit and proc.cells.core[i] and proc.cells.cell[i] in protected}
    packets = defaultdict(list)
    for j, printed in zip(model.packet, model.printed):
        packets[j].append(printed)
    by_mark = dict(route.arrivals)
    traced = [route.cells[0]]
    for index, (j, mark) in enumerate(route.marks, 1):
        word = proc.full_word()
        false = [row for row in packets[j] if failed(row, word)]
        assert len(false) == 1 and false[0][mark] == model.effective[j][mark]
        bit = abs(false[0][mark])-1
        assert proc.cells.cell[bit] in route.cells
        prev = proc.state.bits[bit]
        proc.update(j, mark)
        if proc.vetoes:
            assert proc.state.bits[bit] == prev and index in by_mark
            return index, proc
        assert proc.state.bits[bit] == 1-prev
        if proc.cells.core[bit]:
            if prev:
                del local_lines[bit]
            else:
                parent = -model.effective[j][0]-1
                cell = proc.cells.cell[bit]
                prior = local_lines.get(parent, ())
                local_lines[bit] = prior if prior and prior[-1] == cell else (*prior, cell)
        if index in by_mark:
            assert by_mark[index] == bit
            if traced[-1] != proc.cells.cell[bit]:
                traced.append(proc.cells.cell[bit])
            assert proc.age[bit] == len(traced)-1
            assert local_lines[bit] == tuple(traced)
    return len(route.marks), proc


def honest_routes():
    moves = hops = revisits = 0
    rng = Random(27853)
    for k in (4, 7, 13, 24):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        lanes = ExternalLanes(model, k)
        for mode in range(5):
            bits = canonical(model, k) if mode == 0 else [rng.randrange(2) for _ in range(model.clones)]
            if mode == 1:
                bits = [1]*model.clones
            elif mode == 2:
                bits = [0]*model.clones
            for s in (0, k, 2*k-1):
                bits[model.fibers[2*s+1][0]-1] = 1
            bits += [rng.randrange(2) for _ in range(model.sites-model.clones)]
            for start, length in ((0, 2*k), (k, 7), (2*k-1, 11)):
                route = lanes.generate(bits, start, length)
                assert len(route.marks) <= 55*length and len(route.cells) == length+1
                assert all(a != b for a, b in zip(route.cells, route.cells[1:]))
                assert literal_route(model, k, bits, route)[1].vetoes == 0
                moves += len(route.marks)
                hops += length
                revisits += length+1-len(set(route.cells))
    return moves, hops, revisits


def expansion(k, arcs):
    neighbors = [0]*(2*k)
    for a, b in arcs:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    assert all(v.bit_count() == 4 for v in neighbors)
    best = F(4)
    for mask in range(1, 1 << (2*k-1)):
        size = mask.bit_count()
        cut = sum((other & ~mask).bit_count() for i, other in enumerate(neighbors) if mask >> i & 1)
        best = min(best, F(cut, min(size, 2*k-size)))
    return best


def switched_graphs():
    rng = Random(75637)
    examples, literal, cut_checks = [], 0, 0
    for k, pairs in ((6, 2), (8, 3), (32, 4), (64, 7), (128, 11)):
        for _ in range(200):
            arcs = oriented_graph(k, rng)
            for start in range(k):
                try:
                    changed, path = plant_return(arcs, k, start, pairs)
                except ValueError:
                    continue
                owner = dict(arcs[2*k:3*k])
                owners = [i if i < k else owner[i] for i in path]
                if len(set(owners)) == len(path):
                    break
            else:
                continue
            break
        else:
            raise AssertionError("no disjoint-cell alternating cycle found")
        assert len({frozenset(e) for e in changed}) == 4*k
        assert all(Counter(a[d] for a in arcs) == Counter(a[d] for a in changed) for d in (0, 1))
        if k <= 8:
            initial_h, final_h = expansion(k, arcs), expansion(k, changed)
            assert min(initial_h, final_h) >= F(2, 5)
            cut_checks += 2*((1 << (2*k-1))-1)
        model = SplitRows(frontend(k, changed))
        word = canonical(model, k)
        route = ExternalLanes(model, k).generate(word, start, len(path))
        assert route.sites == (*path, start) and route.cells == (*owners, owners[0])
        cut, blocked = literal_route(model, k, word, route, len(path)-1)
        assert cut == len(route.marks) and blocked.vetoes == 1
        _, allowed = literal_route(model, k, word, route, len(path))
        last = route.arrivals[-1][1]
        assert not allowed.vetoes and allowed.parts[last] == (sum(1 << i for i in owners),)
        examples.append((k, len(path), cut))
        literal += 2*len(route.marks)
    return examples, literal, cut_checks


def incoming_routes():
    rng = Random(4578)
    total = inside = paths = 0
    for k in (4, 10, 21):
        arcs = oriented_graph(k, rng)
        model = SplitRows(frontend(k, arcs))
        lanes = ExternalLanes(model, k)
        for u, v in arcs:
            initial = [rng.randrange(2) for _ in range(model.sites)]
            initial[model.fibers[2*u+1][0]-1] = 1
            route = lanes.follow(initial, (u, v))
            _, proc = literal_route(model, k, initial, route)
            assert proc.vetoes == 0
            total += len(route.marks)
            inside += int(route.cells[0] == route.cells[1])
        seeds = rng.sample(range(2*k), k//2)
        parent = lanes.paths_from(seeds)
        assert len(parent) == 2*k
        for dest in set(parent)-set(seeds):
            walk = [dest]
            while parent[walk[-1]] is not None:
                walk.append(parent[walk[-1]])
            walk.reverse()
            assert walk[0] in seeds and all(b in lanes.arcs[a] for a, b in zip(walk, walk[1:]))
            route = lanes.follow(canonical(model, k), walk)
            literal_route(model, k, canonical(model, k), route)
            paths += 1
    return total, inside, paths


def negative_paths():
    rng = Random(29241)
    marks = complete = 0
    for k in (4, 8, 16):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        for _ in range(6):
            word = [rng.randrange(2) for _ in range(model.sites)]
            process = LabelledRepair(model, word, k, lineage_limit=1, hop_limit=0)
            ones = sum(word[:model.clones])
            while process.failed:
                row = rng.choice(process.failed)
                negative = [i for i, v in enumerate(model.effective[row]) if v < 0]
                assert negative
                process.update(row, rng.choice(negative))
            assert process.steps <= ones and not process.vetoes
            assert not any(failed(row, process.full_word()) for row in model.printed)
            marks += process.steps
            complete += 1
    return complete, marks


def arithmetic():
    assert 400**1600 < 4**400*41**164*359**1436
    assert F(41, 100)-F(2, 201) >= F(2, 5)
    assert F(1, 32)*64 == 2 and 27-F(3, 16)-3*4 > F(1, 2)
    for h in range(1, 17):
        floor = F(1, 2**(3*(h+1))*96**(55*h)*factorial(55*h))
        best_short = F(1, 2**(3*(h+1))*96**h*factorial(h))
        assert 0 < floor <= best_short < 1
    return 16


if __name__ == "__main__":
    print("Honest marked instructions, external hops and within-route revisits", honest_routes())
    print("Switched return circuits, literal steps and enumerated cuts", switched_graphs())
    print("Incoming marked steps, within-cell crossings and paths from active sets", incoming_routes())
    print("Complete all-negative paths and genuine printed marks", negative_paths())
    print("Finite clock floors", arithmetic())
