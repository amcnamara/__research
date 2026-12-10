"""Price transposition adversaries and simulate the actual signed address phases of the square host."""

from collections import Counter
from itertools import permutations, product
from math import asin, ceil, pi, sin, sqrt
from random import Random

import numpy as np

from blind_hall_coverage_on_a_fixed_square_support import encode, recover_scopes
from check_blind_coverage_on_length_only_square_hosts import YES, native_rank_and_word
from reading_permissions_for_blind_square_hall_completions import (
    HiddenPermissionProjection, PORTS, bit_projection, hidden_clauses, rotated_entry, selector, tripled,
)


def sum_of_swaps(k):
    half = k//2
    perms = tuple(permutations(range(k)))
    neighbors = {}
    loads = {}
    for p in perms:
        adjacent = []
        load = Counter()
        parity = sum(j >= half for j in p[:half]) % 2
        for u in range(half):
            for v in range(half, k):
                if (p[u] >= half) == (p[v] >= half):
                    continue
                q = list(p)
                q[u], q[v] = q[v], q[u]
                assert sum(j >= half for j in q[:half]) % 2 != parity
                adjacent.append((tuple(q), u, v))
                load.update(((u, p[u]), (v, p[v]), (u, q[u]), (v, q[v])))
        a = sum(j < half for j in p[:half])
        assert len(adjacent) == a*a+(half-a)**2
        neighbors[p], loads[p] = adjacent, load
    max_product = 0
    for p in perms:
        for q, u, v in neighbors[p]:
            for cell in ((u, p[u]), (u, q[u]), (v, p[v]), (v, q[v])):
                max_product = max(max_product, loads[p][cell]*loads[q][cell])
    degree = min(map(len, neighbors.values()))
    assert 8*degree >= k*k and max_product <= half
    print("permutation side, directed opposite-parity pairs, minimum degree, maximum changed-bit product",
          k, sum(map(len, neighbors.values())), degree, max_product, flush=True)


def masked_law(k):
    """Randomly relabel columns and shift every observed trit at a fixed hidden permutation."""
    initial = tuple(reversed(range(k)))
    law = Counter()
    tests = [(i, j, s) for i, j, s in product(range(k), range(k), range(3))]
    for sigma in permutations(range(k)):
        inverse = tuple(sigma.index(v) for v in range(k))
        renamed = tuple(sigma[j] for j in initial)
        for shifts in product(range(3), repeat=k):
            labels = tuple(((j >= k//2)+shifts[i]) % 3 for i, j in enumerate(initial))
            law[renamed, labels] += 1
            for i, target, s in tests:
                j = inverse[target]
                allowed = ((j >= k//2)+shifts[i]) % 3 == s
                assert bit_projection((i, target, s), renamed, labels) == (
                    allowed and initial[i] == j)
            assert tuple((s-b)%3 for s,b in zip(labels, shifts, strict=True)) == tuple(
                int(j >= k//2) for j in initial)
    assert set(law.values()) == {1}
    return len(law)


def unique_search(marked, rng):
    """Exact single-mark amplitude dilution, numerically replayed with one unmarked dummy address."""
    size = len(marked)
    theta0 = asin(1/sqrt(size))
    iterations = ceil(pi/(4*theta0)-0.5)
    theta = pi/(4*iterations+2)
    start = np.full(size+1, sin(theta), dtype=float)
    start[-1] = sqrt(max(0, 1-size*sin(theta)**2))
    phase = np.ones(size+1)
    phase[:size] -= 2*np.asarray(marked, dtype=float)
    state = start.copy()
    for _ in range(iterations):
        state *= phase
        state = 2*np.dot(start, state)*start-state
    probabilities = state**2
    assert abs(sum(probabilities)-1) < 1e-11
    if sum(marked):
        assert sum(marked) == 1 and probabilities[marked.index(1)] > 1-1e-12
    else:
        assert np.allclose(state, start, atol=1e-12, rtol=0)
    index = rng.choices(range(size+1), probabilities)[0]
    return (index if index < size and marked[index] else None), iterations+1


def full_occurrence_search(clauses, rng):
    n, x = encode(clauses)
    sites = [8*i+p for i in range(len(clauses)) for p in PORTS]
    successors = {}
    calls = 0
    for u in sites:
        candidates = [v for v in sites if v != u]
        marks = [(x >> (n*u+v)) & 1 for v in candidates]
        assert len(marks) and not (x >> (n*n-1) & 1)  # the terminal diagonal is the dummy
        result, used = unique_search(marks, rng)
        successors[u] = u if result is None else candidates[result]
        calls += used
    assert set(successors.values()) == set(sites)
    owners = {}
    for u in sites:
        v = u
        while v not in owners:
            owners[v] = u
            v = successors[v]
    inferred = tuple(tuple(owners[8*i+p] for p in PORTS) for i in range(len(clauses)))
    assert inferred == recover_scopes(n, x)
    # Classical postprocessing for the small cases. There is no general polynomial-time SAT solver here.
    variables = sorted(set(owners.values()))
    for selected in product((0, 1), repeat=len(variables)):
        assignment = dict(zip(variables, selected, strict=True))
        if all(sum(assignment[v] for v in row) == 1 for row in inferred):
            report = tuple(next(i for i, v in enumerate(row) if assignment[v]) for row in inferred)
            guess, word = selector(report)
            assert native_rank_and_word(n, x | guess) == (n-1, word)
            return calls, sum(u == v for u, v in successors.items())
    raise AssertionError("the received original was promised feasible")


def payload_phases():
    rng = Random(195183)
    total = 0
    for k in (2, 3, 4, 8, 17, 32):
        p = rng.sample(range(k), k)
        labels = rng.choices(range(3), k=k)
        n, x = encode(hidden_clauses(p, labels))
        proj = HiddenPermissionProjection(k)
        for i in range(k):
            signs = np.ones(k)
            for port in PORTS:
                signs *= np.array([(-1)**((x >> (n*u + 8*(5*k+i)+port)) & 1)
                                   for u in proj.true_senders])
            theta = asin(1/sqrt(k))
            rounds = int(pi/(4*theta))
            state = np.ones(k)/sqrt(k)
            for _ in range(rounds):
                state *= signs
                state = 2*state.mean()-state
            expected = sin((2*rounds+1)*theta)**2
            assert abs(state[p[i]]**2 - expected) < 1e-12 and expected >= 0.5-1e-12
            total += 3*rounds
    print("actual payload phase queries in independent statevector replays", total)


def equal_multiplicity():
    seen = 0
    for k in (1, 2):
        proj = HiddenPermissionProjection(k)
        for pi in permutations(range(k)):
            for labels in product(range(3), repeat=k):
                old = hidden_clauses(pi, labels)
                n, x = encode(tripled(old))
                for u in range(n):
                    bits = (x >> (n*u)) & ((1 << n)-1)
                    for v in range(n):
                        assert bit_projection(rotated_entry(proj, u, v), pi, labels) == (bits >> v & 1)
                    seen += n
                report = [next(i for i, v in enumerate(row) if v % 6 in (0, 5)) for row in old]
                choices = tuple((s-h) % 3 for s in report for h in range(3))
                guess, named = selector(choices)
                assert native_rank_and_word(n, x | guess) == (n-1, named)
                assert choices.count(2) == len(old)
    print("tripled input raw cells, all matchings per unique source", seen, "4^m")


if __name__ == "__main__":
    for side in (2, 4, 6, 8):
        sum_of_swaps(side)
    print("uniform masked boards at sides two and four", masked_law(2), masked_law(4))
    payload_phases()
    equal_multiplicity()
    rng = Random(471388)
    records = [full_occurrence_search(cc, rng) for cc in (
        ((0, 1, 2),), YES, hidden_clauses((0,), (2,)), hidden_clauses((1, 0), (1, 2)))]
    print("actual source-arc queries and proven singleton occurrences", records)
