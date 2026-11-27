"""Exhaust a rational two-chart gas with shared edge bits and canonical DFS proposals."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


N = 6
HOST = frozenset(range(N))
PORTS = tuple(((i + 1) % N, (i - 1) % N) for i in range(N))
WORDS = range(1 << N)
ALPHA = F(1, 64)
DELTA = F(1, 8 * N)
CUTOFF = 1
CHART_WEIGHTS = (2, 3)


@cache
def subsets(vertices):
    ordered = sorted(vertices)
    return tuple(frozenset(i for j, i in enumerate(ordered) if mask >> j & 1)
                 for mask in range(1 << len(ordered)))


@cache
def dfs_code(component):
    """Return the ordered port walk and its visited set, including the return steps."""
    seen = {min(component)}
    code = []

    def visit(i):
        for port, j in enumerate(PORTS[i]):
            if j in component and j not in seen:
                seen.add(j)
                code.append(port)
                visit(j)
                code.append(PORTS[j].index(i))

    visit(min(component))
    return tuple(code), frozenset(seen)


@cache
def components(selected):
    remaining = selected
    parts = []
    while remaining:
        part = dfs_code(remaining)[1]
        parts.append(part)
        remaining -= part
    return tuple(parts)


def legal(part):
    return len(part) <= N // 2


def closed_neighborhood(part):
    return part.union(j for i in part for j in PORTS[i])


@cache
def reference(b, word):
    return prod(F(2 + ((i + b) % 3), 6) if word >> i & 1
                else F(4 - ((i + b) % 3), 6) for i in HOST)


@cache
def tilt(b, selected, word):
    # Adjacent selected vertices both inspect the same edge bit.
    def factor(i):
        parity = ((word >> ((i - 1) % N)) ^ (word >> i)) & 1
        return ALPHA if parity == (i + b) % 2 else ALPHA / 4
    return prod(factor(i) for i in selected)


@cache
def activity(b, part):
    return sum(reference(b, x) * tilt(b, part, x) for x in WORDS)


@cache
def partition(b, graph):
    return sum(prod(activity(b, c) for c in components(s))
               for s in subsets(graph) if all(map(legal, components(s))))


@cache
def bounds(b, graph):
    # Replace a relative counting oracle by deliberately rounded exact answers.
    z = partition(b, graph)
    lower = (z // DELTA) * DELTA
    upper = lower + DELTA
    assert lower <= z <= upper <= (1 + DELTA) * lower
    return lower, upper


@cache
def decode_long(graph):
    # All codes are counted, including invalid walks, noncanonical walks and over-cap sets.
    valid = {}
    total = 0
    for k in range(CUTOFF + 1, len(graph) + 1):
        for code in product(range(2), repeat=2 * (k - 1)):
            total += 1
            i = min(graph)
            visited = {i}
            for port in code:
                i = PORTS[i][port]
                if i not in graph:
                    break
                visited.add(i)
            else:
                part = frozenset(visited)
                if len(part) == k and legal(part) and code == dfs_code(part)[0]:
                    assert part not in valid
                    valid[part] = ALPHA ** k
    expected = {c for c in subsets(graph) if min(graph) in c and legal(c)
                and len(c) > CUTOFF and dfs_code(c)[1] == c}
    assert set(valid) == expected
    return valid, total


@cache
def transitions(b, graph):
    root = min(graph)
    lower = bounds(b, graph)[0]
    singleton = frozenset({root})
    empty_raw = bounds(b, graph - singleton)[1] / lower
    singleton_raw = activity(b, singleton) * bounds(b, graph - closed_neighborhood(singleton))[1] / lower
    valid, _ = decode_long(graph)
    tail = sum(4 ** (k - 1) * ALPHA ** k for k in range(CUTOFF + 1, len(graph) + 1))
    denominator = empty_raw + singleton_raw + tail
    assert tail <= DELTA and denominator <= 1 + 4 * DELTA
    valid_raw = {frozenset(): empty_raw, singleton: singleton_raw, **valid}
    return {c: h / denominator for c, h in valid_raw.items()}


def next_graph(graph, part):
    return graph - (closed_neighborhood(part) if part else {min(graph)})


@cache
def survival(b, graph):
    if not graph:
        return F(1)
    return sum(p * survival(b, next_graph(graph, c)) for c, p in transitions(b, graph).items())


def proposal_path(b, selected):
    graph = HOST
    probability = F(1)
    short = []
    while graph:
        root = min(graph)
        chosen = next((c for c in components(selected) if root in c), frozenset())
        probability *= transitions(b, graph)[chosen]
        if chosen and len(chosen) <= CUTOFF:
            short.append(chosen)
        graph = next_graph(graph, chosen)
    return probability, short


def check_conditioned_moments():
    families = [(s, frozenset(components(s))) for s in subsets(HOST) if all(map(legal, components(s)))]
    polymers = set().union(*(parts for _, parts in families))
    first = frozenset({0, 1})
    second = frozenset({2, 3})
    # A cap of one retains ties on a pair. A cap of zero requires a strict majority.
    tests = [(), ((first, 1),), ((first, 0),), ((first, 1), (second, 0))]
    inclusions = moments = 0
    for b in (0, 1):
        for caps in tests:
            rows = [(s, parts, activity(b, s)) for s, parts in families
                    if all(len(s & region) <= cap for region, cap in caps)]
            z = sum(weight for _, _, weight in rows)
            for _, required in families:
                mass = sum(weight for _, parts, weight in rows if required <= parts)
                assert mass <= z * prod(activity(b, c) for c in required)
                inclusions += 1
            for region in subsets(HOST):
                if not region:
                    continue
                moment = sum(weight * 2 ** len(s & region) for s, _, weight in rows) / z
                bound = prod(1 + (2 ** len(c & region) - 1) * activity(b, c) for c in polymers)
                assert moment <= bound and bound**4 <= 2 ** len(region)
                tail = sum(weight for s, _, weight in rows if 2 * len(s & region) >= len(region)) / z
                assert tail**2 * 2 ** len(region) <= moment**2
                assert tail**4 * 2 ** len(region) <= 1
                moments += 1
    return inclusions, moments


def main():
    # The joint tilt on these neighbors uses their shared, biased edge bit.
    pair = frozenset({1, 2})
    assert activity(0, pair) == F(13, 131072)
    assert prod(activity(0, frozenset({i})) for i in pair) == F(25, 262144)
    chart_envelope = [h * bounds(b, HOST)[1] for b, h in enumerate(CHART_WEIGHTS)]
    envelope = sum(chart_envelope)
    states = 0
    split = 0
    mixed_sizes = 0
    physical = {}
    accepted = {}
    abort = F(0)
    for b, h in enumerate(CHART_WEIGHTS):
        chart_probability = chart_envelope[b] / envelope
        proposal_sum = F(0)
        chart_mass = F(0)
        for selected in subsets(HOST):
            parts = components(selected)
            if not all(map(legal, parts)):
                continue
            sizes = set(map(len, parts))
            split += len(parts) >= 2
            mixed_sizes += 1 in sizes and any(k > 1 for k in sizes)
            assert activity(b, selected) == prod(activity(b, c) for c in parts)
            path_probability, short = proposal_path(b, selected)
            ones = N - len(selected) if b else len(selected)
            canonical = b == int(2 * ones > N)
            for word in WORDS:
                # Untouched edge bits use their reference law, as do edge bits of long draws.
                ref = reference(b, word)
                q = chart_probability * path_probability * ref
                q *= prod(tilt(b, c, word) / activity(b, c) for c in short)
                proposal_sum += q
                w = h * ref * tilt(b, selected, word)
                chart_mass += w
                assert w <= 2 * envelope * q
                accept_probability = w / (2 * envelope * q) if canonical else F(0)
                if canonical:
                    target_bits = HOST - selected if b else selected
                    key = (target_bits, word)
                    assert key not in physical
                    physical[key] = w
                    accepted[key] = q * accept_probability
                states += 1
        assert chart_mass == h * partition(b, HOST)
        assert proposal_sum == chart_probability * survival(b, HOST)
        abort += chart_probability - proposal_sum

    assert len(physical) == (1 << (2 * N))
    assert 0 < abort < 1
    z = sum(physical.values())
    acceptance = sum(accepted.values())
    assert acceptance == z / (2 * envelope) and acceptance > F(1, 3)
    assert all(accepted[key] / acceptance == w / z for key, w in physical.items())
    codes = sum(decode_long(g)[1] for g in subsets(HOST) if g)
    print(f"{codes} DFS codes, {states} augmented states, {split} split supports, "
          f"{mixed_sizes} mixed short/long supports, {len(physical)} exact target probabilities, "
          f"acceptance {float(acceptance):.6f}.")
    inclusions, moments = check_conditioned_moments()
    print(f"{inclusions} joint inclusion bounds and {moments} local moment/product/tail bounds "
          "under four majority-conditioning choices.")


if __name__ == "__main__":
    main()
