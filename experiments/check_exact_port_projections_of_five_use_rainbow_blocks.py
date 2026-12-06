"""Eliminate private comparison bits and count the exact exposed port words."""

from collections import Counter, defaultdict
from itertools import combinations, product

import numpy as np

from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import compile_five, five_block
from six_occurrences_for_the_signed_rainbow_sat_promise import PORT


def banks():
    cubes = {}
    for role, color in product(range(2), range(3)):
        cubes[role,color] = {b for b in range(32) if all(
            (b >> j & 1) == (a[role] == color)
            for j,(a,v) in enumerate(PORT) if color in (a[role],v[role]))}
    used = [b for c in cubes.values() for b in c]
    assert len(used) == len(set(used)) == 20
    assert [len(cubes[t,c]) for t,c in product(range(2),range(3))] == [2,4,4]*2
    return cubes


def decode_bank(bits, cubes):
    values = [k for k,words in cubes.items() if bits in words]
    assert len(values) <= 1
    return values[0] if values else None


def root_controls():
    edges, rows = five_block()
    assert (len(edges),len(rows)) == (462,564)
    core = edges[:108]
    candidates = []
    for w in range(0,18,2):
        directed = rows[w]
        assert rows[w+1] == tuple(-x for x in directed)
        sites = [abs(v)-1 for v in directed]
        vertices = sorted({u for j in sites for u in core[j]})
        assert len(vertices)==3
        counts = Counter()
        for bits in product(range(2),repeat=3):
            actual = dict(zip(sites,bits,strict=True))
            if not all(any(actual[abs(lit)-1] ^ (lit<0) for lit in r) for r in rows[w:w+2]):
                continue
            winners = [u for u in vertices if all(actual[j] == (core[j][0] == u) for j in sites if u in core[j])]
            assert len(winners)==1
            counts[winners[0]] += 1
        assert set(counts.values())=={2}
        candidates.append(vertices)
    independent = set()
    adjacent = {frozenset(e) for e in core}
    for selected in product(*candidates):
        if not any(frozenset(pair) in adjacent for pair in combinations(selected,2)):
            independent.add(frozenset(selected))
    slices = {frozenset(v for v in product(range(3),repeat=3) if v[k]==c)
              for k,c in product(range(3),repeat=2)}
    assert len(independent)==9 and independent==slices

    comparisons = {edge:i for i,edge in enumerate(core,1)}
    comparisons.update({(b,a):-i for (a,b),i in list(comparisons.items())})
    private = defaultdict(list)
    for i,(u,_) in enumerate(edges[138:],139):
        private[u].append(i)
    states = np.arange(1<<12)
    inspected = 0
    for vertices in candidates:
        for u in vertices:
            private_sites = private[u]
            assert len(private_sites)==12
            var = {v: (states >> j)&1 for j,v in enumerate(private_sites)}
            neighbors = sorted(set(vertices)-{u})
            roots = [comparisons[u,v] for v in neighbors]
            local = [r for r in rows if set(map(abs,r)).intersection(private_sites)]
            internal = [r for r in local if abs(r[-1]) in private_sites]
            tasks = [r for r in local if abs(r[-1]) not in private_sites]
            expected = {i if a==u else -i for i,(a,b) in enumerate(edges[:138],1)
                        if u in (a,b) and i not in set(map(abs,roots))}
            assert {r[-1] for r in tasks} == expected
            for x,y in product(range(2),repeat=2):
                var.update({abs(l):v^(l<0) for l,v in zip(roots,(x,y),strict=True)})
                active = np.ones(len(states),dtype=bool)
                for row in internal:
                    a,b,c = [var[abs(l)]^(l<0) for l in row]
                    active &= (a|b|c).astype(bool)
                forced = np.zeros(len(states),dtype=np.uint16)
                for j,row in enumerate(tasks):
                    left,right = (var[abs(l)]^(l<0) for l in row[:2])
                    forced |= (((1-left)&(1-right)) << j).astype(np.uint16)
                if x and y:
                    assert np.array_equal(states[active],[4095]) and forced[4095] == (1<<len(tasks))-1
                else:
                    assert active[0] and forced[0] == 0
                inspected += len(states)
    return inspected


def extensions():
    edges, rows = five_block()
    cubes = banks()
    projected = set()
    signed = np.array(rows,dtype=np.int16)
    checked = 0
    hostile = None
    for k,c in product(range(3),repeat=2):
        options = [sorted(cubes[int(j//2 == k),c]) for j in range(6)]
        choices = np.array(list(product(*options)),dtype=np.uint32)
        count = len(choices)
        words = np.zeros((count,1+len(edges)),dtype=np.uint8)
        for i,(u,v) in enumerate(edges,1):
            if i<=108 or i>=139:
                words[:,i] = u[k] == c
        patterns = np.zeros(count,dtype=np.uint32)
        for j in range(6):
            patterns |= choices[:,j] << (5*j)
            for b in range(5):
                words[:,109+5*j+b] = (choices[:,j] >> b)&1
        assert projected.isdisjoint(map(int,patterns))
        projected.update(map(int,patterns))
        for row in signed:
            assert np.all(np.any(words[:,np.abs(row)] != (row<0), axis=1))
        if hostile is None:
            w = list(map(int,words[0]))
            for site in range(139,463):
                if w[site] or edges[site-1][0][k] == c:
                    continue
                w[site] = 1
                if all(any(w[abs(l)] ^ (l<0) for l in row) for row in rows):
                    hostile = k,c,site
                    break
                w[site] = 0
        checked += count*len(rows)
    assert len(projected)==24768 and hostile is not None
    return checked,hostile


def coupled_count(source):
    """Count products on actual shared banks by independently joining all clause boxes."""
    image = compile_five(source)
    cubes = banks()
    obligations = defaultdict(list)
    for i, row in enumerate(source):
        for j in range(3):
            for a in (0,1):
                start = 108+10*j+5*a
                obligations[image.names[i][start:start+5]].append((i,j))
    assert all(len(v)==2 for v in obligations.values())
    layers = defaultdict(list)
    for ends in obligations.values():
        (p,j),(q,k)=sorted(ends)
        layers[q].append((p,j,k))
    def visit(chosen, mass):
        q = len(chosen)
        if q == len(source):
            return mass
        total = 0
        for k,c in product(range(3),repeat=2):
            new_mass = mass
            for p,i,j in layers[q]:
                pk,pc=chosen[p]
                new_mass *= len(cubes[int(pk==i),pc] & cubes[int(k==j),c])
                if not new_mass:
                    break
            if new_mass:
                total += visit((*chosen,(k,c)), new_mass)
        return total
    return visit((),1)


if __name__ == "__main__":
    from check_exactly_five_uses_on_the_signed_rainbow_sat_promise import POSITIVE, NEGATIVE
    print("all private words under all root states", root_controls(), flush=True)
    print("passing port extensions, literal checks, noncanonical private flip", 24768, extensions(),flush=True)
    counts = []
    for old in (POSITIVE,NEGATIVE):
        actual=coupled_count(old)
        solutions=sum(all(sum(bits[v] for v in r)==1 for r in old) for bits in product(range(2),repeat=6))
        assert actual == solutions*(2**18+2*4**18)
        counts.append((solutions,actual))
    assert coupled_count(tuple((*POSITIVE, *(tuple(v+6 for v in row) for row in POSITIVE)))) == counts[0][1]**2
    print("connected source solutions and distinct full bank words", counts, flush=True)
