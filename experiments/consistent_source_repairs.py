"""Exact small controls for the weighted signed-clause matching theorem."""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product
from random import Random


@dataclass(frozen=True)
class Row:
    sites: tuple
    signs: tuple
    prices: tuple

    def loss(self, word):
        bits = [word[v] ^ s for v, s in zip(self.sites, self.signs)]
        return self.prices[bits[0]] if len(set(bits)) == 1 else 0


def matching(rows):
    occupants = {}

    def augment(i, used):
        for site in rows[i].sites:
            if site in used:
                continue
            used.add(site)
            if site not in occupants or augment(occupants[site], used):
                occupants[site] = i
                return True
        return False

    for i in range(len(rows)):
        augment(i, set())
    return occupants


def closure(rows, owners):
    reached = set(range(len(rows))) - set(owners.values())
    queue = deque(reached)
    sites = set()
    while queue:
        for v in rows[queue.popleft()].sites:
            sites.add(v)
            if v in owners and owners[v] not in reached:
                reached.add(owners[v])
                queue.append(owners[v])
    return reached, sites


def reach(arcs, start):
    seen = {start}
    stack = [start]
    while stack:
        for v, _ in arcs.get(stack.pop(), ()):
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def good_cycle(arcs, component):
    # The finite control enumerates simple cycles; the theorem uses even-cycle
    # decision in the parity subdivision for its polynomial bound.
    def extend(first, u, path, used, parity):
        for v, d in arcs[u]:
            if v == first and parity == d:
                return path + [(u, v, d)]
            if v not in used and v > first:
                hit = extend(first, v, path + [(u, v, d)], used | {v}, parity ^ d)
                if hit:
                    return hit
        return None

    for u in sorted(component):
        hit = extend(u, u, [], {u}, 0)
        if hit:
            return hit
    return None


def optimize(rows, owners, boundary):
    word = dict(boundary)
    arcs = {}
    for u, i in owners.items():
        row = rows[i]
        s = row.signs[row.sites.index(u)]
        arcs[u] = [(v, 1 ^ t ^ s) for v, t in zip(row.sites,row.signs) if u != v]
    reachable = {u: reach(arcs,u) for u in owners}
    pending = set(owners)
    predicted = 0
    while pending:
        u = min(pending)
        component = {v for v in reachable[u] if v in owners and u in reachable[v]}
        pending -= component
        if any(v not in component for p in component for v, _ in arcs[p]):
            continue
        cycle = good_cycle(arcs,component)
        if cycle:
            word[cycle[0][0]] = 0
            for s, t, d in cycle:
                value = word[s] ^ d
                assert t not in word or word[t] == value
                word[t] = value
        else:
            price, pivot, bit = min(
                (rows[owners[v]].prices[b],v,b) for v in component for b in (0,1))
            row = rows[owners[pivot]]
            word[pivot] = bit ^ row.signs[row.sites.index(pivot)]
            predicted += price
    while set(owners) - word.keys():
        before = len(word)
        for u, outgoing in arcs.items():
            if u not in word:
                for v, d in outgoing:
                    if v in word:
                        word[u] = word[v] ^ d
                        break
        assert len(word) > before
    actual = sum(rows[i].loss(word) for i in owners.values())
    assert predicted == actual
    return predicted, word


def random_control():
    rng = Random(917)
    checked = mixed = 0
    for n in range(3,9):
        for repeat in range(36):
            rows = [Row(tuple(rng.sample(range(n),3)), tuple(rng.randrange(2) for _ in range(3)),
                        tuple(rng.randrange(6) for _ in range(2)))
                    for _ in range(rng.randrange(1,n+5))]
            owners = matching(rows)
            core, sites = closure(rows,owners)
            exterior = {v:i for v,i in owners.items() if i not in core}
            boundary = sorted(set(range(n)) - exterior.keys())
            truth = {}
            for x in product(range(2),repeat=n):
                key = tuple(x[v] for v in boundary)
                value = sum(row.loss(x) for row in rows)
                truth[key] = min(truth.get(key,value),value)
            for b in truth:
                pins = dict(zip(boundary,b))
                price, word = optimize(rows,exterior,pins)
                assert sites <= pins.keys()
                assert sum(rows[i].loss(pins) for i in core) + price == truth[b]
                assert sum(row.loss(word) for row in rows) == truth[b]
                checked += 1
                mixed += bool(core and exterior)
    assert mixed
    return checked,mixed


def fano_and_torus():
    lines = [tuple((i+j)%7 for j in (0,1,3)) for i in range(7)]
    rows = [Row(line,(0,0,0),(3+i,17-i)) for i,line in enumerate(lines)]
    owners = matching(rows)
    assert len(owners) == 7
    phases = 0
    for mask in range(128):
        signed = [Row(row.sites, tuple((mask >> v) & 1 for v in row.sites),
                      row.prices[::-1] if mask & 1 else row.prices) for row in rows]
        optimum, _ = optimize(signed,owners,{})
        brute = min(sum(row.loss(x) for row in signed) for x in product(range(2),repeat=7))
        assert optimum == brute == 3
        phases += 1
    side = 8
    torus = []
    for i in range(side):
        for j in range(side):
            v = i*side+j
            torus.append(Row((v,i*side+(j+1)%side,((i+1)%side)*side+j),
                             (0,0,(i+j)%2),(1,3)))
    price, _ = optimize(torus,{i:i for i in range(len(torus))},{})
    assert price == 0
    return phases,len(torus)


def lifted_cost_control():
    rng = Random(16)
    checked = 0
    for _ in range(10):
        rows = [Row(tuple(rng.sample(range(4),3)),tuple(rng.randrange(2) for _ in range(3)),
                    tuple(rng.randrange(4) for _ in range(2))) for _ in range(6)]
        best = min(sum(r.loss(x) for r in rows) for x in product(range(2),repeat=4))
        relaxed = None
        for z in product((-3,-1,1,3),repeat=4):
            word = tuple(int(t > 0) for t in z)
            value = 0
            for row in rows:
                s = sum(z[v]*(-1)**g for v,g in zip(row.sites,row.signs))
                value += (row.prices[0]*max(0,-1-s)+row.prices[1]*max(0,s-1))//2
            assert sum(r.loss(word) for r in rows) <= value
            relaxed = value if relaxed is None else min(relaxed,value)
            checked += 1
        assert relaxed == best
    return checked


def clone_control():
    old = [Row((0,1,2),(0,b,c),(1,1)) for b,c in product(range(2),repeat=2)]
    words = tuple(product(range(2),repeat=6))
    checks = 0
    for size in (3,4):
        rows = old[:size]
        clones = [Row(tuple(2*v+a for v,a in zip(r.sites,copy)),r.signs,r.prices)
                  for r in rows for copy in product(range(2),repeat=3)]
        owners = matching(clones)
        core, sites = closure(clones,owners)
        assert len(core) == len(clones) and len(sites) == 6
        old_best = min(sum(r.loss(z) for r in rows) for z in product(range(2),repeat=3))
        costs = []
        for x in words:
            value = sum(r.loss(x) for r in clones)
            decoded = [sum(r.loss(tuple(x[2*v+a] for v,a in enumerate(copy))) for r in rows)
                       for copy in product(range(2),repeat=3)]
            assert value == sum(decoded) and min(decoded)*8 <= value
            costs.append(value)
            checks += 1
        assert min(costs) == 8*old_best == (0 if size == 3 else 8)
    return checks


if __name__ == "__main__":
    checked,mixed = random_control()
    phases,sites = fano_and_torus()
    print(f"{checked} exact conditional core optima, {mixed} with both a core and a fringe.")
    print(f"{phases} weighted Fano orientations and a {sites}-site shared torus passed.")
    print(f"{lifted_cost_control()} odd integer lifts and {clone_control()} clone words passed.")
