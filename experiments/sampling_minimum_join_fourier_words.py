"""Classical cactus readout for integer real product amplitudes, and exact controls."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import Random


def bits(mask, n):
    return [(mask >> i) & 1 for i in range(n)]


def character(mask):
    return (-1) ** (mask.bit_count() % 2)


def incidence(edge):
    i, j = edge
    return (1 << i) ^ (1 << j)


def boundary(edges, z):
    result = 0
    for i, edge in enumerate(edges):
        if (z >> i) & 1:
            result ^= incidence(edge)
    return result


def cactus_blocks(edges, n):
    """The fundamental cycles must be edge-disjoint. Return cycle or bridge blocks."""
    forest = [[] for _ in range(n)]
    used = set()
    blocks = []
    for edge_id, (start, end) in enumerate(edges):
        parent = {start: None}
        pending = [start]
        while pending and end not in parent:
            v = pending.pop()
            for w, e in forest[v]:
                if w not in parent:
                    parent[w] = (v, e)
                    pending.append(w)
        if end not in parent:
            forest[start].append((end, edge_id))
            forest[end].append((start, edge_id))
        else:
            cycle = [edge_id]
            v = end
            while v != start:
                v, e = parent[v]
                cycle.append(e)
            if used.intersection(cycle):
                raise ValueError("overlapping fundamental cycles")
            used.update(cycle)
            blocks.append((sorted(cycle), True))
    blocks.extend(([i], False) for i in range(len(edges)) if i not in used)
    return blocks


def quantize(weights, probabilities, delta):
    """Common downward rounding of canonical prefix sums for two product laws."""
    masses = {0: (F(1), F(1))}
    transitions = []
    for weight, p in zip(weights[1:], probabilities[1:]):
        temp = defaultdict(lambda: [F(0), F(0)])
        for value, pair in masses.items():
            for h, q in enumerate((p, 1-p)):
                temp[value][h] += pair[h] * (1-q)
                temp[value + weight][h] += pair[h] * q
        dest = {}
        first = None
        load = F(0)
        for value in sorted(temp):
            mass = sum(temp[value]) / 2
            if mass > delta / 2:
                dest[value] = value
                first = None
                load = F(0)
            else:
                if first is None or load + mass > delta / 2:
                    first = value
                    load = F(0)
                dest[value] = first
                load += mass
        transitions.append({v: (dest[v], dest[v+weight]) for v in masses})
        new = defaultdict(lambda: [F(0), F(0)])
        for value, pair in temp.items():
            for h in (0, 1):
                new[dest[value]][h] += pair[h]
        masses = new
    return transitions


def cycle_machine(length, residual, rounded=None, total_weight=0):
    """The initial state is None. Input bits are z before the residual shift."""
    states = {None}
    layers = []
    for i in range(length):
        layer = {}
        for state in states:
            targets = []
            for z in (0, 1):
                y = z ^ residual
                if i == 0:
                    targets.append((y, y if rounded is None else 0))
                else:
                    first, count = state
                    value = count + y if rounded is None else rounded[i-1][count][y ^ first]
                    targets.append((first, value))
            layer[state] = tuple(targets)
        states = {s for choices in layer.values() for s in choices}
        layers.append(layer)
    if rounded is None:
        accept = {(first, count) for first, count in states
                  if 2*count < length or (2*count == length and first == 0)}
    else:
        accept = {(first, value) for first, value in states
                  if (2*value < total_weight) == (first == 0)}
    return layers, accept


def accepted(machine, word):
    layers, accept = machine
    state = None
    for layer, bit in zip(layers, word):
        state = layer[state][bit]
    return state in accept


class WalshReadout:
    def __init__(self, machine, amplitudes):
        self.layers, self.accept = machine
        self.amplitudes = amplitudes
        # Coherent terminal sum over all accepting automaton states.
        environments = [{(s, t): 1 for s in self.accept for t in self.accept}]
        for layer, (a, b) in reversed(list(zip(self.layers, amplitudes))):
            future = environments[-1]
            matrix = {}
            for s, (s0, s1) in layer.items():
                for t, (t0, t1) in layer.items():
                    matrix[s, t] = a*a*future.get((s0, t0), 0) + b*b*future.get((s1, t1), 0)
            environments.append(matrix)
        self.environment = list(reversed(environments))

    def step(self, i, vector, bit):
        result = defaultdict(int)
        a, b = self.amplitudes[i]
        sign = 1 - 2*bit
        for s, coef in vector.items():
            s0, s1 = self.layers[i][s]
            result[s0] += a*coef
            result[s1] += sign*b*coef
        return result

    def mass(self, i, vector):
        return sum(x*y*self.environment[i].get((s, t), 0)
                   for s, x in vector.items() for t, y in vector.items())

    def amplitude(self, word):
        vector = {None: 1}
        for i, bit in enumerate(word):
            vector = self.step(i, vector, bit)
        return sum(vector.get(s, 0) for s in self.accept)

    def sample(self, rng):
        vector = {None: 1}
        result = []
        for i in range(len(self.layers)):
            branches = [self.step(i, vector, y) for y in (0, 1)]
            masses = [self.mass(i+1, branch) for branch in branches]
            assert sum(masses) == 2*self.mass(i, vector)
            choice = int(rng.randrange(sum(masses)) >= masses[0])
            vector = branches[choice]
            result.append(choice)
        return result


def sample_cactus(edges, n_right, n_left, left_masks, phase, amplitudes, rng,
                  additive_weights=None, tolerance=F(1, 10)):
    """Sample (left word, right word, residual). Bits of each result are site/edge indexed.

    Amplitudes are unnormalized integer pairs, positive norm per edge. Additive
    weights must uniquely choose a side of each complementary cycle pair.
    """
    m = len(edges)
    x_left = rng.randrange(1 << n_left)
    z = [int(rng.randrange(a*a + b*b) >= a*a) for a, b in amplitudes]
    effective = [(a, b*character(x_left & mask)*character((phase >> j) & 1))
                 for j, ((a, b), mask) in enumerate(zip(amplitudes, left_masks))]
    labels = [None] * m
    residual = 0
    for block, cycle in cactus_blocks(edges, n_right):
        local = [effective[i] for i in block]
        if cycle:
            rounded, total = None, 0
            if additive_weights is not None:
                weights = [additive_weights[i] for i in block]
                probs = [F(b*b, a*a + b*b) for a, b in local]
                rounded = quantize(weights, probs, tolerance*tolerance/(4*m))
                total = sum(weights)
            first = cycle_machine(len(block), 0, rounded, total)
            r = int(not accepted(first, [z[i] for i in block]))
            machine = cycle_machine(len(block), 1, rounded, total) if r else first
            if r:
                residual |= sum(1 << j for j in block)
        else:
            machine = ([{None: (None, None)}], {None})
        reader = WalshReadout(machine, local)
        while True:
            y = reader.sample(rng)
            if not cycle or sum(y) % 2 == 0:
                break
        for j, val in zip(block, y):
            labels[j] = val
    adjacency = [[] for _ in range(n_right)]
    for (i, j), y in zip(edges, labels):
        adjacency[i].append((j, y))
        adjacency[j].append((i, y))
    x_right = {}
    for root in range(n_right):
        if root in x_right:
            continue
        x_right[root] = rng.randrange(2)
        pending = [root]
        while pending:
            i = pending.pop()
            for j, y in adjacency[i]:
                if j not in x_right:
                    x_right[j] = x_right[i] ^ y
                    pending.append(j)
                assert x_right[j] == x_right[i] ^ y
    return x_left, sum(x << i for i, x in x_right.items()), residual


def assignment_amplitudes(amplitudes, phase):
    m = len(amplitudes)
    return [character(z & phase) * prod(a[(z >> i) & 1] for i, a in enumerate(amplitudes))
            for z in range(1 << m)]


def dense_residuals(edges):
    """Least Hamming word, then lexicographically least in printed edge order."""
    groups = defaultdict(list)
    for z in range(1 << len(edges)):
        groups[boundary(edges, z)].append(z)
    residual = {}
    for group in groups.values():
        leader = min(group, key=lambda z: (z.bit_count(), bits(z, len(edges))))
        residual.update((z, z ^ leader) for z in group)
    return residual


def cactus_control():
    edges = [(0,1), (1,2), (2,3), (3,0), (3,4), (4,5), (5,3), (5,6)]
    n = 7
    masks = [1, 1, 2, 1, 2, 2, 1, 2]
    amp = [(1 + i % 3, (-1)**i * (1+i % 2)) for i in range(len(edges))]
    residual = dense_residuals(edges)
    blocks = cactus_blocks(edges, n)
    checks = 0
    for x_left in range(4):
        phase = 77 ^ sum((1 << i) for i, v in enumerate(masks) if character(v & x_left) == -1)
        coeff = assignment_amplitudes(amp, phase)
        by_r = defaultdict(list)
        for z, r in residual.items():
            by_r[r].append(z)
        for r, fiber in by_r.items():
            readers = []
            for block, cycle in blocks:
                local_r = (r >> block[0]) & 1
                machine = cycle_machine(len(block), local_r) if cycle else ([{None: (None, None)}], {None})
                reader = WalshReadout(machine, [(amp[i][0], amp[i][1]*character((phase >> i)&1))
                                                 for i in block])
                if cycle:
                    even = sum(reader.amplitude(bits(y, len(block)))**2 for y in range(1 << len(block))
                               if y.bit_count() % 2 == 0)
                    assert even == (1 << (len(block)-1)) * reader.mass(0, {None: 1})
                readers.append(reader)
            for x in range(1 << n):
                y = [int(character(x & incidence(edge)) == -1) for edge in edges]
                factored = prod(reader.amplitude([y[i] for i in block])
                                for reader, (block, _) in zip(readers, blocks))
                direct = sum(coeff[z]*character(x & boundary(edges,z)) for z in fiber)
                assert direct == factored
                checks += 1
    rng = Random(93479)
    for weights in (None, [128,64,32,16,8,4,2,1]):
        for _ in range(16):
            left, right, r = sample_cactus(edges, n, 2, masks, 77, amp, rng, weights)
            assert 0 <= left < 4 and 0 <= right < 1 << n and boundary(edges, r) == 0
    return checks


def middle_function(edges):
    incidence_by_vertex = defaultdict(set)
    for i, (a, b) in enumerate(edges):
        incidence_by_vertex[a].add(i)
        incidence_by_vertex[b].add(i)

    def info(inside):
        return sum(1 << v for v, ids in incidence_by_vertex.items()
                   if ids & inside and ids - inside)
    return info


def middle_set_dp(edges, tree, residual, phase, amplitudes, pinned, x):
    m = len(edges)
    info = middle_function(edges)

    def grade_max(a, b):
        return a if abs(a) >= abs(b) else b

    def node(branch):
        if isinstance(branch, int):
            i = branch
            inside = {i}
            middle = info(inside)
            edge = incidence(edges[i])
            r = (residual >> i) & 1
            tables = []
            for z in (0, 1):
                table = {0: (0, 0)}
                if not edge & ~middle:
                    sign = 2*(z ^ r) - 1
                    elem = (sign, sign * (m-i))
                    table[edge] = max(elem, table.get(edge, (-m-1, 0)))
                tables.append(tuple(sorted(table.items())))
            sums = defaultdict(int)
            for z, zz in product((0, 1), repeat=2):
                diff = edge if z != zz else 0
                if diff & ~middle & ~pinned:
                    continue
                coef = amplitudes[i][z]*amplitudes[i][zz]
                coef *= character((phase >> i) & (z ^ zz)) * character(diff & x & pinned)
                sums[tables[z], tables[zz], diff & middle] += coef
            return inside, sums

        ea, a = node(branch[0])
        eb, b = node(branch[1])
        inside = ea | eb
        middle = info(inside)

        @lru_cache(None)
        def merge(t1, t2):
            result = {}
            for p, (score, grade) in t1:
                for q, (other_score, other_grade) in t2:
                    syndrome = p ^ q
                    if syndrome & ~middle:
                        continue
                    val = (score + other_score, grade_max(grade, other_grade))
                    result[syndrome] = max(result.get(syndrome, (-m-1, 0)), val)
            return tuple(sorted(result.items()))

        sums = defaultdict(int)
        for (t1, t2, d1), coef in a.items():
            for (s1, s2, d2), val in b.items():
                diff = d1 ^ d2
                if diff & ~middle & ~pinned:
                    continue
                key = (merge(t1, s1), merge(t2, s2), diff & middle)
                sums[key] += coef*val
        return inside, sums

    _, sums = node(tree)
    accepted_table = ((0, (0, 0)),)
    return sums.get((accepted_table, accepted_table, 0), 0)


def lex_leader(edges, tree, reference):
    """Minimum Hamming join with the reference boundary, using the supplied edge tree."""
    m = len(edges)
    middle = middle_function(edges)

    def node(branch):
        if isinstance(branch, int):
            i = branch
            inside = {i}
            b = middle(inside)
            entries = {}
            for y in (0, 1):
                diff = incidence(edges[i]) if y != ((reference >> i) & 1) else 0
                if diff & ~b:
                    continue
                cost = y*((1 << m) + (1 << (m-1-i)))
                item = (cost, y << i)
                entries[diff] = min(entries.get(diff, item), item)
            return inside, entries
        e1, left = node(branch[0])
        e2, right = node(branch[1])
        inside = e1 | e2
        b = middle(inside)
        entries = {}
        for p, (c1, w1) in left.items():
            for q, (c2, w2) in right.items():
                diff = p ^ q
                if diff & ~b:
                    continue
                item = (c1+c2, w1|w2)
                entries[diff] = min(entries.get(diff, item), item)
        return inside, entries

    _, entries = node(tree)
    return entries[0][1]


def sample_bounded_width(edges, tree, n_right, n_left, left_masks, phase, amplitudes, rng):
    """Whole-word sampler for lex joins, with an edge decomposition supplied as nested pairs."""
    left = rng.randrange(1 << n_left)
    z = sum(int(rng.randrange(a*a+b*b) >= a*a) << i for i, (a,b) in enumerate(amplitudes))
    r = z ^ lex_leader(edges, tree, z) if edges else 0
    if not edges:
        return left, rng.randrange(1 << n_right), 0
    shifted = phase ^ sum(1 << i for i, mask in enumerate(left_masks) if character(mask & left) == -1)
    right = 0
    for k in range(n_right):
        pinned = (1 << (k+1))-1
        masses = [middle_set_dp(edges, tree, r, shifted, amplitudes, pinned, right|(b << k))
                  for b in (0, 1)]
        assert min(masses) >= 0 and sum(masses) > 0
        right |= int(rng.randrange(sum(masses)) >= masses[0]) << k
    return left, right, r


def width_control():
    # One biconnected graph, two triangles sharing an edge. The subtrees
    # interleave in the lexicographic tie order.
    edges = [(0,1), (1,2), (2,0), (1,3), (3,0)]
    tree = ((3, (1, 4)), (0, 2))
    amplitudes = [(1,2), (2,-1), (2,3), (-1,2), (1,3)]
    residual = dense_residuals(edges)
    checks = 0
    for z, r in residual.items():
        assert lex_leader(edges, tree, z) == z ^ r
    rng = Random(2303)
    for _ in range(12):
        left, right, r = sample_bounded_width(edges, tree, 4, 2, [1, 2, 1, 2, 1],
                                               31, amplitudes, rng)
        assert 0 <= left < 4 and 0 <= right < 16 and r in residual.values()
    for phase in (1, 22):
        coeff = assignment_amplitudes(amplitudes, phase)
        for r in set(residual.values()):
            dense = [sum(coeff[z]*character(x & boundary(edges,z)) for z in residual
                         if residual[z] == r)**2 for x in range(16)]
            for k in range(5):
                pinned = (1 << k) - 1
                for x in range(1 << k):
                    weight = middle_set_dp(edges, tree, r, phase, amplitudes, pinned, x)
                    assert (1 << (4-k)) * weight == sum(d for j,d in enumerate(dense) if j & pinned == x)
                    checks += 1
    return checks


def quantile_control():
    n = 13
    weights = [(1 << n) + (1 << i) for i in range(n)]
    probs = [F(1+(i%3), 4) for i in range(n)]
    delta = F(1, 24)
    rounded = quantize(weights, probs, delta)
    approx = cycle_machine(n, 0, rounded, sum(weights))
    failures = F(0)
    limit = 1 << n
    for z in range(limit):
        word = bits(z, n)
        accept = accepted(approx, word)
        assert accept != accepted(approx, bits((limit-1)^z, n))
        exact = 2*sum(v*w for v,w in zip(word,weights)) < sum(weights)
        if accept != exact:
            failures += prod(p if b else 1-p for b,p in zip(word,probs))
    assert 0 < failures <= n*delta
    return failures, max(map(len, rounded))


def nonlocal_tie_control():
    n = 4
    truth = [int((z & 7) in (1, 2, 4) and (z >> 3)) for z in range(1 << n)]
    for x in range(1 << n):
        groups = [sum(character(x & z) for z, value in enumerate(truth) if value == f) for f in (0,1)]
        fourier = sum(character(x & z) * (-1)**value for z, value in enumerate(truth))
        assert 2 * sum(v*v for v in groups) == ((1 << (2*n)) if not x else 0) + fourier**2
    return len(truth)


def forest_rank_control():
    edges = [(0,1), (1,2), (2,0), (1,3), (3,0)]
    guards = [0, 1, 2, 0, 1]
    m = len(edges)

    def balance(ids, signing):
        adjacency = [[] for _ in range(4)]
        for i in ids:
            u, v = edges[i]
            adjacency[u].append((v, i))
            adjacency[v].append((u, i))
        word, trees = {}, 0
        for root in range(4):
            if root in word:
                continue
            trees += 1
            word[root] = 0
            pending = [root]
            while pending:
                u = pending.pop()
                for v, i in adjacency[u]:
                    if v not in word:
                        word[v] = word[u] ^ ((signing >> i) & 1)
                        pending.append(v)
        wrong = [i for i in ids if word[edges[i][0]] ^ word[edges[i][1]] ^ ((signing >> i)&1)]
        rank = len(ids) - 4 + trees
        assert len(wrong) <= rank
        return wrong, rank

    checks = 0
    for signing in range(1 << m):
        wrong, rank = balance(list(range(m)), signing)
        for poles in range(1 << m):
            best = sum(min(sum(guards[i]==g and (poles>>i)&1 == polarity for i in wrong)
                           for polarity in (0,1)) for g in range(3))
            assert 2*best <= rank
            for left in range(8):
                ids = [i for i in range(m) if ((poles>>i)&1) == ((left>>guards[i])&1)]
                balance(ids, signing)
                checks += 1
    return checks


if __name__ == "__main__":
    print("cactus residual/word amplitudes:", cactus_control())
    print("bounded-width right prefix probabilities:", width_control())
    print("weighted tie disagreement, largest rounded layer:", quantile_control())
    print("nonlocal tie Fourier atoms:", nonlocal_tie_control())
    print("active spanning-forest rank bounds:", forest_rank_control())
