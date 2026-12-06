"""Exact finite domain counts, folded cosets, received gauges, and the unequal-size boundary."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from exact_folded_sat_domains_by_signed_bank_degrees import degree_witnesses, xor_bank_probes


def xor(bits):
    return sum(bits) % 2


def question_counts(holes, designated):
    """Exact optional counts for a designated XOR of old bits on different triples."""
    counts = [1, 0]
    for j, h in enumerate(holes):
        if j not in designated:
            counts = [7*c for c in counts]
        else:
            w = [4, 4]
            w[h >> designated[j] & 1] -= 1
            counts = [counts[0]*w[0]+counts[1]*w[1], counts[0]*w[1]+counts[1]*w[0]]
    return counts


def separating_axes(first, second):
    j = next(i for i in range(len(first)) if first[i] != second[i])
    bit = next(b for b in range(3) if (first[j]^second[j]) >> b & 1)
    others = [i for i in range(len(first)) if i != j][:2]
    for i in others:
        if (first[i]^second[i]) & 1 == 0:
            return {j: bit, i: 0}
    return {j: bit, **dict.fromkeys(others, 0)}


def separating_counts():
    checks = 0
    for a, b in combinations(product(range(8), repeat=3), 2):
        axes = separating_axes(a, b)
        plus, other = question_counts(a, axes), question_counts(b, axes)
        assert plus == other[::-1] and max(plus) == (343+7**(3-len(axes)))//2
        assert plus[0] != plus[1]
        checks += 1
    return checks


def true_coset_union():
    # Two signed 49-label products. On the nine-point AND fiber, each coset
    # has 511 proper neighbors. All optional masks below are below the top.
    domains = [{(x,y) for x,y in product(range(8), repeat=2) if x != h and y != 0} for h in (0,1)]
    sets = [sorted(8*y+x for x,y in d if x & 2 == 0 and y & 1 == 0) for d in domains]
    assert list(map(len, sets)) == [9, 9] and len(set(sets[0]) & set(sets[1])) == 6
    cubes = [{sum(1 << j for j in points) for n in range(10) for points in combinations(o, n)} for o in sets]
    assert all(len(c) == 512 for c in cubes)
    shared = cubes[0] & cubes[1]
    names = dict(zip(sorted(cubes[0] | cubes[1]), Random(3871).sample(range(1, 961), 960), strict=True))
    edges = [(names[a], names[b], int((a+b) % 3 == 0)) for c in cubes for a,b in combinations(sorted(c), 2)]
    # Repeat, rephase, reverse and add collisions. Neither sign instances nor repeated
    # copies nor a folded self-pair may increase the distinct-neighbor count.
    contaminated = edges + [(b, a, 1 ^ s) for a,b,s in edges] + [(i, i, 0) for i in names.values()]
    for arms in (([], contaminated), (contaminated, [])):
        seen = degree_witnesses(arms, (9, 9), len(names))
        assert seen.keys() == {names[m] for m in shared}
        assert all(n == 959 and cap == 511 for _, cap, n in seen.values())
    return len(shared), len(names)-len(shared), len(contaminated)


def projected_truth_tables():
    # These are the hole projections of the antipodal two-plus-three K3,3 source.
    # Each independent block realizes both target bits. Check every nonconstant
    # one-, two- and three-input function in the same spread-of-sizes interface.
    count = 0
    for u in (1, 2, 3):
        addresses = list(product((0,1), repeat=u))
        for f in range(1 << len(addresses)):
            sizes = [sum((f >> i & 1) * weight(z,h) for i,z in enumerate(addresses)) for h in addresses]
            assert (len(set(sizes)) == 1) == (f in (0, (1 << len(addresses)) - 1))
            count += 1
    return count


def weight(z,h):
    n = 1
    for a,b in zip(z,h,strict=True):
        n *= 3 if a == b else 4
    return n


def received_cut_lookup():
    scopes = [(1,2,3),(4,5,6),(7,8,9)]
    rng = Random(67325)
    axes = tuple(v for scope in scopes for v in scope)
    functions = [(v,) for v in axes]
    for n in (2, 3):
        functions.extend(x for blocks in combinations(scopes,n) for x in product(*blocks))
    rng.shuffle(functions)
    rephase = [rng.getrandbits(1) for _ in functions]
    columns = {v: (functions.index((v,)), rephase[functions.index((v,))]) for v in axes}
    # A signed one-hole question in each block. Use only the received evaluation vectors.
    rows = []
    for a in product(range(7), repeat=3):
        bits = {v: a[(v-1)//3] >> ((v-1)%3) & 1 for v in axes}
        rows.append(tuple(xor(bits[i] for i in f)^b for f,b in zip(functions,rephase,strict=True)))
    probes = set(xor_bank_probes([None]*len(functions), columns, scopes, rows))
    assert len(probes) == 54
    assert all(len(functions[k]) in (2,3) and m == (343+7**(3-len(functions[k])))//2 for k,m in probes)
    return len(probes)


def upward_connections():
    # The excluded canonical masks are a union of powersets of old intersections.
    # A missing ordinary direction leaves two layers, which a top toggle joins.
    checked = 0
    for n in range(2, 6):
        all_bits = (1 << n)-1
        for m0 in range(all_bits):
            for m1 in range(m0, all_bits):
                exclusive = {a for a in range(1 << n) if a & ~m0 and a & ~m1}
                if not any((all_bits ^ a) in exclusive for a in exclusive):
                    continue
                for absent in range(n+1):
                    graph = nx.Graph()
                    graph.add_nodes_from(exclusive)
                    directions = [(1 << j) if j < n else all_bits for j in range(n+1) if j != absent]
                    graph.add_edges_from((a,a^d) for a in exclusive for d in directions if a^d in exclusive)
                    assert nx.is_connected(graph)
                    checked += 1
    return checked


if __name__ == '__main__':
    print('Opposite extremal signed XOR counts on three-factor pairs', separating_counts())
    print('Real 49-label AND cosets: shared, exclusive, repeated signed records', true_coset_union())
    print('Unequal-size antipodal controls, acquired XOR columns, deletion-free connections',
          projected_truth_tables(), received_cut_lookup(), upward_connections())
