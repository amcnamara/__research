"""Literal packet-boundary transfers, clamped source mass, and exact emitted histogram scores."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from random import Random

from growing_cycle_pattern_histograms import euler_count, histogram
from interior_selector_marginal import A, IDENTITY, W, bridge, mul, private, trace_chain
from physical_cycle_wall_locations import edge_slots
from sampler_local_views import mgg_edges


BITS = (0, 1)


@cache
def raw_bridge(length, demand=0):
    return [[value//3 for value in row] for row in bridge(length, demand)]


def add(tables):
    return [[sum(m[i][j] for m in tables) for j in range(3)] for i in range(3)]


@cache
def packet(controls, spacer, probe=False, twisted=False):
    ans = raw_bridge(spacer-1)
    for pos, truth in enumerate(controls):
        ans = mul(ans, private(truth, probe=probe))
        end = pos+1 == len(controls)
        ans = mul(ans, raw_bridge(1 if end else spacer, int(end and twisted)))
    return ans


@cache
def work_packet(left, right, pin, t0, t1, slot):
    return add([packet((int(pin or not left), *edge_slots(left, right, slot, (t0, t1), aux)), 2)
                for aux in product(BITS, repeat=2)])


def packet_boundaries():
    rng = Random(631)
    literal = inequalities = 0
    for spacer in (2, 3, 5):
        rho = F(W**spacer+2, W**spacer-1)
        end_rho = F(W+2, W-1)
        activity = F(15*A+3, 15*A+5)
        for _ in range(12):
            blocks = [tuple(rng.randrange(2) for _ in range(m)) for m in (4, 2, 5)]
            probe = (rng.randrange(2),)
            direct = [mul(private(c), raw_bridge(spacer)) for block in blocks for c in block]
            direct.append(mul(private(probe[0], probe=True), raw_bridge(spacer, 1)))
            parts = [packet(v, spacer) for v in blocks]+[packet(probe, spacer, True, True)]
            assert trace_chain(direct) == trace_chain(parts)
            literal += 1
            word = blocks[0]
            for changed in (0b0001, 0b0110, 0b1001, 0b1111):
                new = tuple(c ^ (changed >> i & 1) for i, c in enumerate(word))
                old_tab, new_tab = packet(word, spacer), packet(new, spacer)
                ideal = activity**(new.count(0)-word.count(0))
                spread = rho**(2*changed.bit_count()) * end_rho**2
                for i, j in product(range(3), repeat=2):
                    assert ideal/spread <= F(new_tab[i][j], old_tab[i][j]) <= ideal*spread
                    inequalities += 1
    return literal, inequalities


def native_source():
    n, sites = 3, 9
    edges = mgg_edges(3)
    slots = (0, 1, 0)
    total = Counter()
    checks = 0
    for tau in product(BITS, repeat=sites):
        rest = IDENTITY
        for t in tau:
            rest = mul(rest, add([packet((int(t or not y),), 2) for y in BITS]))
        for i, j in edges:
            rest = mul(rest, packet((int(not tau[i] or tau[j]), int(not tau[j] or tau[i])), 2))
        rest = mul(rest, packet((tau[0],), 2, True, True))
        tables = [{(a, b): work_packet(a, b, tau[i], *tau[n+2*i:n+2*i+2], slots[i])
                   for a, b in product(BITS, repeat=2)} for i in range(n)]
        terms = {}
        for x in product(BITS, repeat=n):
            factors = [tables[i][x[i], x[(i+1)%n]] for i in range(n)]
            terms[x] = trace_chain(factors+[rest])
            total["".join(map(str, x))] += terms[x]
        # Compute each clamped mass by propagating source and ternary boundary
        # colors, separately from the complete-word transfer above.
        for prefix in ("", "0", "1", "01", "11"):
            target = sum(w for x, w in terms.items() if "".join(map(str, x)).startswith(prefix))
            value = 0
            for x0, root in product(BITS, range(3)):
                if prefix and x0 != int(prefix[0]):
                    continue
                dp = {(x0, root): 1}
                for i in range(n):
                    after = Counter()
                    for (a, color), weight in dp.items():
                        for b in BITS:
                            if (i+1 == n and b != x0) or (i+1 < len(prefix) and b != int(prefix[i+1])):
                                continue
                            for z, factor in enumerate(tables[i][a, b][color]):
                                after[b, z] += weight*factor
                    dp = after
                value += sum(weight*rest[z][root] for (_, z), weight in dp.items())
            assert value == target
            checks += 1
    return total, checks


def feasible(counts, start, root):
    """Weak connectivity and the prescribed Euler trail degree imbalance."""
    out, inc = Counter(), Counter()
    neighbors = defaultdict(set)
    for edge, n in counts.items():
        if n:
            a, b = edge[:-1], edge[1:]
            out[a] += n
            inc[b] += n
            neighbors[a].add(b)
            neighbors[b].add(a)
    if not out:
        return start == root
    vertices = set(out) | set(inc) | {start, root}
    if any(out[v]-inc[v] != int(v == start)-int(v == root) for v in vertices):
        return False
    seen, stack = {start}, [start]
    while stack:
        v = stack.pop()
        for u in neighbors[v]-seen:
            seen.add(u)
            stack.append(u)
    return vertices <= seen


def euler_words(hist):
    counts = dict(hist)
    n = sum(counts.values())
    roots = sorted({edge[:-1] for edge in counts})
    def visit(root, here, letters, remaining):
        if not remaining:
            yield letters[:n]
            return
        for bit in "01":
            edge = here+bit
            if not counts.get(edge, 0):
                continue
            counts[edge] -= 1
            if feasible(counts, edge[1:], root):
                yield from visit(root, edge[1:], letters+bit, remaining-1)
            counts[edge] += 1
    for root in roots:
        yield from visit(root, root, root, n)


def dyadic_raw(weights, exponent):
    """Build normalized finite-word probabilities from rounded clamped child counts."""
    n = len(next(iter(weights)))
    prefix_mass = Counter()
    for word, wt in weights.items():
        for i in range(n+1):
            prefix_mass[word[:i]] += wt
    den = 1 << exponent
    nodes = {"": 1}
    for _ in range(n):
        after = {}
        for prefix, num in nodes.items():
            one = F(prefix_mass[prefix+"1"], prefix_mass[prefix])
            ticks = max(1, min(den-1, round(den*one)))
            after[prefix+"0"] = num*(den-ticks)
            after[prefix+"1"] = num*ticks
        nodes = after
    assert sum(nodes.values()) == den**n
    return {word: F(wt, den**n) for word, wt in nodes.items()}


def score_controls(raw, lengths):
    norm = sum(raw.values())
    target = {w: F(z, norm) for w, z in raw.items()}
    q = dyadic_raw(raw, 24)
    assert all(p/2 <= q[w] <= 2*p for w, p in target.items())
    checks = words = 0
    for length in lengths:
        classes = defaultdict(set)
        for word in raw:
            classes[histogram(word, length)].add(word)
        hist_norm = moment = mean_size = F(0)
        for h, members in classes.items():
            enumerated = list(euler_words(h))
            assert sorted(enumerated) == sorted(members)
            assert euler_count(h) == len(members)
            scored = sum(q[w] for w in enumerated)
            hist_norm += scored
            per_word = scored/len(members)
            moment += sum(target[w]**2/per_word for w in members)
            mean_size += len(members)*sum(target[w] for w in members)
            checks += 1
            words += len(members)
        assert hist_norm == 1 and moment <= 2*mean_size
    return checks, words


def large_fibers():
    checked = 0
    for length in (2, 3, 5, 8):
        k = 8
        fixture = None
        for bits in product(BITS, repeat=k):
            if sum(bits) != k//2:
                continue
            w = "".join(("11"+"0"*length) if b else ("1"+"0"*(length+1)) for b in bits)
            h = histogram(w, length)
            if fixture is None:
                fixture = h
            assert h == fixture
            checked += 1
        assert euler_count(fixture) >= comb(k, k//2)
    return checked


if __name__ == "__main__":
    literal, inequalities = packet_boundaries()
    weights, clamps = native_source()
    physical_h, physical_words = score_controls(weights, (1, 2, 3))
    synthetic = {"".join(map(str, w)): 1+sum((i+1)*(j+2) for i in range(9)
                 for j in range(i+1, 9) if w[i] == w[j] == 1) for w in product(BITS, repeat=9)}
    other_h, other_words = score_controls(synthetic, (2, 3, 4, 5))
    certificates = large_fibers()
    print(f"Compared {literal} complete twisted packet traces and {inequalities:,} fixed-boundary ratios.")
    print(f"Verified {clamps:,} clamped transfers on all 4,096 native source-selector assignments.")
    print(f"Scored {physical_h+other_h:,} complete fibers and {physical_words+other_words:,} indexed words "
          f"including {certificates} repeated-block examples.")
