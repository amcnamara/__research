"""Construct a perfect word by certified oppositions on the nonlinear NAE lift."""

import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
from random import Random

from signed_nae_clause_orbits import Parities, Residual, select_pair


def sign(x):
    return 1 if x > 0 else -1


def row_holds(row, word):
    return len({word[abs(x)] ^ (x < 0) for x in row}) > 1


def make_rows(neighborhoods):
    left_count = max(i for nbrs in neighborhoods for i in nbrs) + 1
    ref = list(range(1, left_count+1))
    last = left_count
    rows = []
    for a, b in zip(ref, ref[1:]):
        u, v = last+1, last+2
        last += 2
        rows.extend(((a, u, v), (a, -b, -v), (a, -b, -u)))
    rails = [(last+2*i+1, last+2*i+2) for i in range(left_count)]
    last += 2*left_count
    for r, (a, b) in zip(ref, rails):
        rows.extend(((r, a, b), (-r, a, b)))
    for neighbors in neighborhoods:
        for choice in product((0, 1), repeat=len(neighbors)):
            s, t = last+1, last+2
            last += 2
            rows.extend((rails[i][bit], s, t) for i, bit in zip(neighbors, choice))
    return rows


def grid(size):
    assert size >= 4 and size % 2 == 0
    coordinates = list(product(range(size), repeat=2))
    left = {site: k for k, site in enumerate(p for p in coordinates if sum(p) % 2 == 0)}
    return [tuple(sorted(left[(i+a) % size, (j+b) % size] for a,b in
                         ((0,-1),(0,1),(-1,0),(1,0))))
            for i,j in coordinates if (i+j) % 2]


def scramble(rows, seed):
    rng = Random(seed)
    sites = sorted({abs(x) for row in rows for x in row})
    names = sites.copy()
    rng.shuffle(names)
    labels = {v: w*rng.choice((-1,1)) for v,w in zip(sites,names)}
    moved = []
    for row in rows:
        phase = rng.choice((-1,1))
        new = [phase*sign(x)*labels[abs(x)] for x in row]
        rng.shuffle(new)
        moved.append(tuple(new))
    rng.shuffle(moved)
    return moved


class Structure:
    def __init__(self, rows):
        self.rows = rows
        self.lit = [{abs(x): x for x in row} for row in rows]
        self.degree = Counter(abs(x) for row in rows for x in row)
        self.wires = []
        self.wire_rows = defaultdict(list)
        self.controls = defaultdict(list)
        self.groups = defaultdict(dict)
        for index, row in enumerate(rows):
            sites = set(map(abs,row))
            private = sorted(v for v in sites if self.degree[v] == 2)
            rails = sorted(v for v in sites if self.degree[v] == 34)
            if len(private) == 2:
                self.wires.append((index, private))
            elif private:
                self.wire_rows[private[0]].append(index)
            elif len(rails) == 2:
                self.controls[tuple(rails)].append(index)
            else:
                assert len(rails) == 1
                a = rails[0]
                pair = tuple(sorted(sites-{a}))
                assert all(self.degree[s] == 4 for s in pair)
                assert a not in self.groups[pair]
                self.groups[pair][a] = index
        self.scopes = defaultdict(list)
        for pair, by_site in self.groups.items():
            assert len(by_site) == 4
            self.scopes[frozenset(by_site)].append(pair)
        for pairs in self.scopes.values():
            pairs.sort()

    def rail_exchange(self, a, b, current):
        alpha = sign(self.lit[current][a]*self.lit[current][b])
        mapping = {a: alpha*b, b: alpha*a}
        for scope, pairs in self.scopes.items():
            if a not in scope:
                continue
            others = scope-{a}
            other_pairs = self.scopes[others | {b}]
            assert len(pairs) == len(other_pairs)
            shared = min(others)
            for first, second in zip(pairs, other_pairs):
                old = self.lit[self.groups[first][shared]]
                new = self.lit[self.groups[second][shared]]
                for x,y in zip(first, second):
                    flip = sign(old[x]*old[shared]*new[y]*new[shared])
                    mapping[x], mapping[y] = flip*y, flip*x
        return mapping


def solve(rows):
    layout = Structure(rows)
    dsu, pins = Parities(layout.degree), []
    counts = Counter()
    processed = set()
    rng = Random(0)

    def commit(index, exchange=None):
        assert index not in processed
        row = rows[index]
        if exchange is None:
            pair, why = select_pair(rows, pins, index, dsu, rng)
        else:
            a, b, mapping = exchange
            residual = Residual(rows, pins, index)
            assert abs(mapping[a]) == b and residual.check_map(mapping)
            assert all(dsu.relation(row[i], row[j]) is None for i,j in ((0,1),(0,2),(1,2)))
            # The third site's different native degree excludes all other
            # nontrivial orbits. This is select_pair's first moved omission.
            third = next(abs(x) for x in row if abs(x) not in (a, b))
            assert layout.degree[third] != layout.degree[a] == layout.degree[b]
            pair = tuple(x for x in row if abs(x) != min(a, b))
            why = "orbit"
        assert why != "guess" and pair and dsu.oppose(*pair)
        counts[why] += 1
        pins.append(pair)
        processed.add(index)
        return set(map(abs, pair))

    for index, private in layout.wires:
        pinned = commit(index)
        for v in sorted(private, key=lambda v: v not in pinned):
            companion, = layout.wire_rows[v]
            commit(companion)
    for (a, b), indices in layout.controls.items():
        first, second = indices
        mapping = layout.rail_exchange(a, b, first)
        commit(first, (a, b, mapping))
        commit(second)
    for by_site in layout.groups.values():
        for index in by_site.values():
            commit(index)
    assert len(processed) == len(rows)
    word = {v: dsu.root(v)[1] for v in layout.degree}
    assert all(row_holds(row, word) for row in rows)
    return word, counts


def finite_controls():
    # Exhaust all 16 actual sites, including the wire, both rail controls,
    # and all four right groups, before projecting to four shared sites.
    small = make_rows([(0,1)])
    kept, total = set(), 0
    for bits in product(range(2), repeat=16):
        word = dict(enumerate(bits, 1))
        if all(row_holds(row, word) for row in small):
            kept.add(tuple(word[v] for v in (5,7,9,10)))
            total += 1
    target = {(x,y,s,t) for x,y,s,t in product(range(2),repeat=4)
              if len({x,s,t}) > 1 and len({y,s,t}) > 1}
    assert kept == target and len(target) == 10
    assert total == 2 * 3 * 4 * 3**2 * 2**2
    print("Two-parent printed witnesses:", total, "projection:", len(kept), "of 16 words")
    for size in (4,6,8):
        rows = make_rows(grid(size))
        left = size**2//2
        for seed in (17,46):
            moved = scramble(rows,seed)
            _, counts = solve(moved)
            assert counts == {"orbit": 18*left-1, "parity": 51*left-2}
            print("Torus",size,"seed",seed,"native rows",len(rows),dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, help="JSON array of the signed rows in any order")
    args = parser.parse_args()
    if args.rows:
        rows = [tuple(row) for row in json.loads(args.rows.read_text())]
        word, counts = solve(rows)
        print(json.dumps({"word": word, "choices": counts, "native_loss": 0}))
    else:
        finite_controls()


if __name__ == "__main__":
    main()
