"""Small independent checks of C1, the port model, and the brace reduction."""

from collections import defaultdict
from itertools import combinations, permutations
from math import prod
from random import Random


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def subsets(items):
    for bits in range(1 << len(items)):
        yield sum(1 << e for j, e in enumerate(items) if bits >> j & 1)


def reachable(source, adj):
    seen = {source}
    queue = [source]
    for u in queue:
        for v in adj.get(u, ()):
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def ordered_components(vertices, edges):
    adj = defaultdict(list)
    for a, b in edges:
        if a in vertices and b in vertices:
            adj[a].append(b)
    reaches = {u: reachable(u, adj) for u in vertices}
    todo = set(vertices)
    comps = []
    while todo:
        u = min(todo)
        comp = {v for v in reaches[u] if u in reaches[v]}
        todo -= comp
        comps.append(comp)
    # Reachability strictly decreases along every condensation arc.
    return sorted(comps, key=lambda comp: -len(reaches[min(comp)]))


def cycle_line(comp, ids, edges, labels):
    adj = defaultdict(list)
    for e in ids:
        a, b = edges[e]
        adj[a].append((b, labels[e]))
        adj[b].append((a, labels[e]))
    pot = {min(comp): 0}
    queue = list(pot)
    for a in queue:
        for b, value in adj[a]:
            if b not in pot:
                pot[b] = value ^ pot[a]
                queue.append(b)
    assert set(pot) == comp
    images = {labels[e] ^ pot[edges[e][0]] ^ pot[edges[e][1]] for e in ids} - {0}
    return next(iter(images), 0) if len(images) <= 1 else None


def local_images(comp, ids, edges, labels, line, needs):
    active = set()
    needs = dict(needs)
    while any(needs.values()):
        sources = [a for a in comp if needs[a] > 0]
        if not sources:
            return set()
        source = sources[0]
        paths = {source: ()}
        queue = [source]
        sink = None
        for a in queue:
            if needs[a] < 0:
                sink = a
                break
            for e in ids:
                tail, head = edges[e]
                if e in active:
                    tail, head = head, tail
                if tail == a and head not in paths:
                    paths[head] = paths[a] + (e,)
                    queue.append(head)
        if sink is None:
            return set()
        active ^= set(paths[sink])
        needs[source] -= 1
        needs[sink] += 1
    base = xor(labels[e] for e in active)
    if not line:
        return {base}
    bit = line & -line
    cover = defaultdict(list)
    for e in ids:
        a, b = edges[e]
        if e in active:
            a, b = b, a
        for i in (0, 1):
            cover[a, i].append((b, i ^ bool(labels[e] & bit)))
    odd = any((v, 1) in reachable((v, 0), cover) for v in comp)
    return {base, base ^ line} if odd else {base}


def component_solver(word, labels, cut):
    edges = list(zip(word, word[1:] + word[:1]))
    n = len(set(word))
    comps = ordered_components(set(range(n)) - cut, edges)
    chosen = [e for e, (a, b) in enumerate(edges) if a in cut or b in cut]
    comp_data = []
    for comp in comps:
        internal = [e for e, (a, b) in enumerate(edges) if a in comp and b in comp]
        incoming = [e for e, (a, b) in enumerate(edges) if b in comp and a not in comp]
        outgoing = [e for e, (a, b) in enumerate(edges) if a in comp and b not in comp]
        fresh = [e for e in outgoing if edges[e][1] not in cut]
        line = cycle_line(comp, internal, edges, labels)
        if line is None:
            return None
        assert len(fresh) <= 2 * len(cut)
        comp_data.append((comp, internal, incoming, outgoing, fresh, line))
    answer = set()
    for fixed in subsets(chosen):
        if any(sum((fixed >> e & 1) * ((a == v) - (b == v))
                   for e, (a, b) in enumerate(edges)) for v in cut):
            continue
        states = {(0, xor(labels[e] for e in chosen if fixed >> e & 1))}
        for comp, internal, incoming, outgoing, fresh, line in comp_data:
            next_states = set()
            incoming_mask = sum(1 << e for e in incoming)
            for crossing, signature in states:
                for new in subsets(fresh):
                    incident = crossing | fixed | new
                    needs = {v: 0 for v in comp}
                    for e in incoming:
                        needs[edges[e][1]] += incident >> e & 1
                    for e in outgoing:
                        needs[edges[e][0]] -= incident >> e & 1
                    if sum(needs.values()):
                        continue
                    outgoing_signature = xor(labels[e] for e in fresh if new >> e & 1)
                    for add in local_images(comp, internal, edges, labels, line, needs):
                        next_states.add(((crossing & ~incoming_mask) | new,
                                         signature ^ outgoing_signature ^ add))
            states = next_states
        assert all(crossing == 0 for crossing, _ in states)
        answer.update(value for _, value in states)
    return answer


def exact_flow(word, labels):
    m = len(word)
    positions = [[i for i, v in enumerate(word) if v == x] for x in set(word)]
    hits = set()
    for s in range(1 << m):
        if all(sum(((s >> i) & 1) - ((s >> ((i - 1) % m)) & 1) for i in visit) == 0
               for visit in positions):
            hits.add(xor(labels[e] for e in range(m) if s >> e & 1))
    return hits


def matching_sums(adj, combine):
    states = {0: {0}}
    for neighbors in adj:
        nex = defaultdict(set)
        for used, values in states.items():
            for b, weight in neighbors:
                if not used >> b & 1:
                    nex[used | 1 << b].update(combine(v, weight) for v in values)
        states = nex
    return states.get((1 << len(adj)) - 1, set())


def port_check(word, labels, want):
    m = len(word)
    adj = [[(e, labels[e])] + [(j, 0) for j in range(m) if word[j] == word[(e+1) % m]]
           for e in range(m)]
    total = xor(labels)
    assert {s ^ total for s in matching_sums(adj, int.__xor__)} == want
    radix = 2 * m + 3
    def packed(label):
        return sum(radix**j for j in range(3) if label >> j & 1)
    packed_adj = [[(j, packed(label)) for j, label in row] for row in adj]
    exact_weights = matching_sums(packed_adj, int.__add__)
    for target in range(8):
        wanted = [m + ((m & 1) ^ (target >> j & 1)) for j in range(3)]
        scores = set(exact_weights)
        for j, digit in enumerate(wanted):
            for _ in range(digit//2):
                scores |= {value + 2*radix**j for value in scores}
        assert (sum(d * radix**j for j, d in enumerate(wanted)) in scores) == ((target ^ total) in want)
    for j in range(3):
        for parity in range(2):
            target = m + ((m & 1) ^ parity)
            for c in range(m+1):
                sums = [c + 2 * d for d in range(target//2+1)]
                assert max(sums) < radix and ((target in sums) == (c % 2 == parity))


def brace_check(adj, t):
    n = len(adj)
    layers = max(t + 1, 3)
    host = []
    for i in range(layers):
        for neighbors in adj:
            internal = [(i*n+b, w if i == 0 else 0) for b, w in neighbors]
            cross = [(((i+1) % layers)*n+b, 1) for b in range(n)]
            host.append(internal + cross)
    assert (t in matching_sums(host, int.__add__)) == (t in matching_sums(adj, int.__add__))
    nbors = [sum(1 << b for b, _ in row) for row in host]
    # Explicit strong Hall test for the brace.
    for size in range(1, len(host) - 1):
        for rows in combinations(nbors, size):
            joined = 0
            for r in rows:
                joined |= r
            assert joined.bit_count() >= size + 2



def minimal_components(word, labels):
    edges = list(zip(word, word[1:] + word[:1]))
    best = {}
    for s in range(1 << len(edges)):
        if any(sum((s >> e & 1) * ((a == v) - (b == v)) for e, (a, b) in enumerate(edges))
               for v in set(word)):
            continue
        signature = xor(labels[e] for e in range(len(edges)) if s >> e & 1)
        groups = []
        for colour in (0, 1):
            adj = defaultdict(list)
            for e, (a, b) in enumerate(edges):
                if s >> e & 1 == colour:
                    adj[a].append(b)
                    adj[b].append(a)
            remaining = set(adj)
            while remaining:
                vs = reachable(min(remaining), adj)
                remaining -= vs
                groups.append(xor(labels[e] for e, (a, _) in enumerate(edges)
                                  if a in vs and s >> e & 1 == colour))
        if signature not in best or len(groups) < len(best[signature]):
            best[signature] = groups
    for target, groups in best.items():
        if target:
            for size in range(1, len(groups)):
                assert all(xor(vs) for vs in combinations(groups, size))
    return best

def main():
    rng = Random(491070)
    checks = port_checks = brace_checks = 0
    for n in range(1, 6):
        for _ in range(12):
            word = list(range(n)) * 2
            rng.shuffle(word)
            labels = [rng.randrange(8) for _ in word]
            exact = exact_flow(word, labels)
            if n <= 4:
                port_check(word, labels, exact)
                port_checks += 1
            for h in range(min(n, 2)+1):
                cut = set(rng.sample(range(n), h))
                ans = component_solver(word, labels, cut)
                if ans is not None:
                    assert ans == exact
                    checks += 1
    for _ in range(10):
        adj = [[(b, rng.randrange(2)) for b in range(2) if a == b or rng.randrange(2)]
               for a in range(2)]
        for t in range(3):
            brace_check(adj, t)
            brace_checks += 1
    cycle = [[(0, 1), (2, 0)], [(0, 0), (1, 0)], [(1, 0), (2, 1)]]
    block = [[(0, 1), (1, 0)], [(0, 0), (1, 0)]]
    assert matching_sums(cycle, int.__add__) == {0, 2}
    assert matching_sums(block, int.__add__) == {0, 1}
    for weight in range(10):
        edge_count = 2 * max(2, weight) - 1
        for ends_used, expected in ((True, weight), (False, 0)):
            covered = set(range(edge_count + 1)) if ends_used else set(range(1, edge_count))
            choice = 0
            for t in range(edge_count):
                if t in covered and t+1 in covered:
                    covered -= {t, t+1}
                    choice += (t % 2 == 0 and t < 2*weight)
            assert not covered and choice == expected
    blue = {(0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (2, 0), (3, 3), (4, 1), (4, 4)}
    assert all(i*j == 0 or j == i or j == 1+i%4 for i, j in blue)
    fiber = [p for p in permutations(range(5)) if set(enumerate(p)) <= blue]
    assert len(fiber) == 3 and {p.index(0) for p in fiber} == {2}
    def signed_term(p, parameter):
        inversions = sum(a > b for i, a in enumerate(p) for b in p[i+1:])
        return (-1)**inversions * prod((parameter + i)**j for i, j in enumerate(p))
    assert [signed_term(p, -2) for p in fiber] == [-32, 64, -32]
    assert sum(signed_term(p, 1) for p in fiber) == 78720
    word = [0, 1, 2, 0, 1, 2]
    labels = [3, 6, 4, 0, 0, 1]
    assert 1 in exact_flow(word, labels)
    assert xor(labels[e] for e in (0, 4, 5)) == xor(labels[e] for e in (3, 1, 2)) == 2
    assert exact_flow(word, labels) == {0, 1, 2, 4, 7}
    for k in range(2, 6):
        # Euler tour with a loop at either end and a directed digon on each link.
        chain = [0] + list(range(k)) + list(reversed(range(k)))[:-1]
        gains = [1] + [1 << j for j in range(1, k)] + [(1 << k)-1] + [0]*(k-1)
        target = xor(([1 << j for j in range(k)] + [(1 << k)-1])[::2])
        assert len(minimal_components(chain, gains)[target]) == k+1
    for _ in range(12):
        sample = list(range(4))*2
        rng.shuffle(sample)
        gains = [rng.randrange(8) for _ in range(7)]
        gains.append(xor(gains))
        minimal_components(sample, gains)
    trans_routes = ['012045', '342042', '012045', '342042', '015315', '345312', '015315', '345312']
    used_lifted = set()
    for initial, route in enumerate(trans_routes):
        vertex, sheet = 0, initial
        vertices = {(vertex, sheet)}
        for e in map(int, route):
            assert word[e] == vertex and (e, sheet) not in used_lifted
            used_lifted.add((e, sheet))
            vertex, sheet = word[(e+1) % 6], sheet ^ labels[e]
            assert (vertex, sheet) not in vertices
            vertices.add((vertex, sheet))
        assert vertex == 0 and sheet == initial ^ 3
    assert len(used_lifted) == 48
    sign_obstruction = ['012345', '012453', '023145', '052143', '123450', '152340']
    support = set()
    product_parity = 0
    for digits in sign_obstruction:
        p = tuple(map(int, digits))
        assert set(p) == set(range(6))
        assert all(i == j or word[(i+1) % 6] == word[j] for i, j in enumerate(p))
        support ^= set(enumerate(p))
        product_parity ^= sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2
    assert not support and product_parity == 1
    print(f'{checks} SCC checks, {port_checks} port graphs, {brace_checks} brace reductions, C6 cut mismatch, biwheel centered cancellation, cycle-partition miss, Pfaffian obstruction, all-sheet routing false positive, 16 component checks')


if __name__ == '__main__':
    main()
