"""Exact Walsh controls and exhaustive proof-tree replay on the 361-row OR source."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_odd_bases_on_signed_source_clauses import points
from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from girth_in_the_truth_heat_bath_barrier import incidence_girth
from near_parity_signs_for_blind_row_bases import (
    basis_coordinates, cyclic_latin_scopes, draw_near_parity_rows, isolated_marks,
    latin_near_parity_fixture, row_neighbors, stacked_regular_scopes, zero_compatible_basis,
)
from odd_bases_on_signed_source_clauses import basis_fiber, greedy_basis, odd_equation


def search_tree(rows):
    masks = literal_masks(rows)
    sites = max(abs(v) for row in rows for v in row)

    def visit(one, zero):
        units = []
        while True:
            votes = [0]*sites
            for j,(pos,neg) in enumerate(masks):
                if pos & one or neg & zero:
                    continue
                free = (pos | neg) & ~(one | zero)
                if not free:
                    return units, "conflict", j, ()
                if not free & (free-1):
                    units.append(j)
                    one |= free & pos
                    zero |= free & neg
                    break
                value = 4 if free.bit_count() == 2 else 1
                while free:
                    bit = free & -free
                    votes[bit.bit_length()-1] += value
                    free ^= bit
            else:
                break
        remaining = ((1 << sites)-1) & ~(one | zero)
        if not remaining:
            return units, "model", one, ()
        bit = (1 << max(range(sites), key=votes.__getitem__)) if any(votes) else (remaining & -remaining)
        children = visit(one, zero|bit), visit(one|bit, zero)
        return units, "split", bit.bit_length(), children

    return visit(0, 0)


def replay_tree(rows, tree):
    """Check each forced literal or conflicting row, and both sides of every split."""
    sites = {abs(v) for row in rows for v in row}
    counts, models = Counter(), []

    def remaining(row, values):
        if any(values.get(abs(v)) == (v > 0) for v in row if abs(v) in values):
            return None
        return [v for v in row if abs(v) not in values]

    def visit(node, values):
        units, tag, data, children = node
        for i in units:
            unassigned = remaining(rows[i], values)
            assert unassigned is not None and len(unassigned) == 1
            v, = unassigned
            values[abs(v)] = v > 0
            counts["unit"] += 1
        counts[tag] += 1
        if tag == "conflict":
            assert not children and remaining(rows[data],values) == []
        elif tag == "model":
            assert not children and sites == values.keys()
            assert all(remaining(row,values) is None for row in rows)
            assert data == sum(1 << (v-1) for v, value in values.items() if value)
            models.append(data)
        else:
            assert tag == "split" and data in sites-values.keys() and len(children) == 2
            for bit, child in enumerate(children):
                visit(child, {**values, data: bool(bit)})

    visit(tree,{})
    assert len(set(models)) == len(models)
    return tuple(sorted(models)), counts


def fixture():
    rows, basis = latin_near_parity_fixture()
    equations = list(map(odd_equation, rows))
    assert len(rows) == 361 and len(basis) == 55 and incidence_girth(57,rows) == 6
    assert [j for j,(_,b) in enumerate(equations) if b] == [57]
    assert len(zero_compatible_basis(rows)) == len(basis)
    models, tree = replay_tree(rows,search_tree(rows))
    assert models == (0, 274877906943, 144114913198473215)
    assert all(sum((a&u).bit_count()%2 != b for a,b in equations) == 1 for u in models)
    fiber = points(basis_fiber(rows,basis))
    costs = sorted(loss(literal_masks(rows),u) for u in fiber)
    assert costs == [38,38,41,45] and 38*128 > 13*361
    lifts = sum(realize_source_word(rows,u,decorated)
                for u in (*models,*fiber) for decorated in (False,True))
    return tree, costs, lifts


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for block in range(0,len(result),2*step):
            for i in range(block,block+step):
                a,b = result[i],result[i+step]
                result[i],result[i+step] = a+b,a-b
        step *= 2
    return result


def mark_controls():
    graphs = [
        tuple(frozenset(j for j in range(10) if abs(i-j)==1) for i in range(10)),
        tuple(frozenset({(i-1)%9,(i+1)%9}) for i in range(9)),
        row_neighbors(cyclic_latin_scopes(3)),
    ]
    checks = 0
    for graph in graphs:
        m = len(graph)
        for activity in (F(1,8), F(2,9)):
            a,b = activity.numerator, activity.denominator
            masses = [0]*(1 << m)
            for active in range(1 << m):
                marks = isolated_marks(graph,[i for i in range(m) if active >> i & 1])
                assert all(graph[i].isdisjoint(marks) for i in marks)
                count = active.bit_count()
                masses[sum(1<<i for i in marks)] += a**count*(b-a)**(m-count)
            transform = walsh(masses)
            assert transform[0] == b**m
            for t in range(1,1 << m):
                centers, blocked = [], set()
                for i in range(m):
                    if t>>i & 1 and i not in blocked:
                        centers.append(i)
                        blocked.update({i},graph[i],*(graph[j] for j in graph[i]))
                upper = prod(1-2*activity*(1-activity)**len(graph[j]) for j in centers)
                assert F(abs(transform[t]),b**m) <= upper
                checks += 1
    return checks


def representation_controls():
    scopes = cyclic_latin_scopes(3)
    m = len(scopes)
    masks = [odd_equation(row)[0] for row in scopes]
    checked = 0
    rng = Random(180073)
    for _ in range(24):
        basis = greedy_basis(scopes,rng.sample(range(m),m))
        coordinates = basis_coordinates(scopes,basis)
        predicted = []
        for row in range(m):
            actual = 0
            for j,i in enumerate(basis):
                if coordinates[row] >> j & 1:
                    actual ^= masks[i]
            assert actual == masks[row]
        rows, marked = draw_near_parity_rows(scopes,F(1,8),rng)
        bword = sum(1<<j for j,i in enumerate(basis) if i in marked)
        for offset in (0,1,5):
            changed = [tuple(-v if p==0 and offset>>j & 1 else v for p,v in enumerate(rows[i]))
                       for j,i in enumerate(basis)]
            # Solve the forced equations on the original nine sites.
            words = points(basis_fiber(changed,range(len(changed))))
            assert all(len({(u&mask).bit_count()%2 for u in words})==1 for mask in masks)
            predicted = [(c&(bword^offset)).bit_count()%2 for c in coordinates]
            assert all(predicted == [(u&a).bit_count()%2 for a in masks] for u in words)
            for size in (1,2):
                for take in combinations(sorted(set(range(m))-set(basis)),size):
                    relation = 0
                    for i in take:
                        relation ^= coordinates[i]
                    assert (relation&(bword^offset)).bit_count()%2 == sum(predicted[i] for i in take)%2
                    checked += 1
    layers = stacked_regular_scopes(17,2,rng)
    assert len(layers) == 48*17 and set(Counter(v for row in layers for v in row).values()) == {48}
    return checked


def corner_controls():
    count = 0
    for marked in (False,True):
        allowed = (3,5,6) if marked else (1,2,4,7)
        for w in range(8):
            e = w.bit_count()%2 != marked
            per = F(sum(w==c for c in allowed), len(allowed))
            assert per==0 if not e else (per==0 if w==0 else per>=F(1,4))
            if not marked and not e:
                for i in range(3):
                    assert sum(w^(1<<i)==c for c in allowed)==1
            count += 1
    assert F(15,16)*F(15,32)-F(1,128)==F(221,512)
    assert F(221,2048)-F(13,128)==F(13,2048)
    return count


if __name__ == "__main__":
    print("361-row proof tree, full prescribed fiber losses and native row lifts", fixture(), flush=True)
    print("isolated-mark Walsh bounds", mark_controls(), flush=True)
    print("biased prediction character replays with basis shifts", representation_controls(), flush=True)
    print("literal corner parity and single-site sensitivity controls", corner_controls(), flush=True)
