"""Test the entire typed two-site projection, including local swaps and signed native names."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from acquiring_words_on_typed_two_site_exteriors import (
    ExteriorComponents, TypedTwoSiteExteriors, loss, native_projected_word, solve_gf2,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed


def layered_host(n, layers, rng):
    """A simple finite host with two regular pivot types and no repeated socket at a pivot."""
    if n < 28 or layers < 1:
        raise ValueError("a layer requires 28 distinct core components")
    stars = []
    for _ in range(layers):
        for kind in (0, 1):
            k = 14-kind
            perm = list(range(n))
            rng.shuffle(perm)
            shifts = rng.sample(range(n), 2*k)
            for i in range(n):
                stars.append((kind, tuple(perm[(i+j) % n] for j in shifts)))
    return stars


def planted_rows(n, stars, rng, *, leaves=True):
    plant = [(rng.randrange(2), rng.randrange(2)) for _ in range(n)]
    rows = []
    fresh = 2*n+len(stars)+1
    for j, (kind, contacts) in enumerate(stars):
        k = 14-kind if leaves else 15
        if len(contacts) != 2*k or len(contacts) != len(set(contacts)):
            raise ValueError("the core contacts must be distinct and balanced")
        p = 2*n+j+1
        h = rng.randrange(2)
        for i, c in enumerate(contacts):
            negative = int(2*i >= len(contacts))
            corner = [0, 0]
            corner[kind] = plant[c][kind] ^ h ^ negative ^ 1
            corner[1-kind] = rng.randrange(2)
            a = 2*c+1
            rows.append(((-1)**negative*p, (-1)**corner[0]*a, (-1)**corner[1]*(a+1)))
        for sign in (1, -1):
            for _ in range(1+kind if leaves else 0):
                rows.append((sign*p, rng.choice((-1, 1))*fresh, rng.choice((-1, 1))*(fresh+1)))
                fresh += 2
    return rows


def local_identities():
    controls = 0
    for h, sign, r, swap, a, b, f, g in product((0, 1), repeat=8):
        t, corner = (a, b), (f, g)
        projection = t[r^swap] ^ corner[r] ^ swap*(f^g)
        assert projection == t[r^swap] ^ corner[r^swap]
        if projection == 1 ^ h ^ sign:
            assert (h ^ sign) or t != corner
        controls += 1
    # Uniform root posterior at every fully observed signed path, including both row types.
    posteriors = 0
    for r0, r1, sign0, sign1 in product((0, 1), repeat=4):
        edges = ((0, 0, r0, sign0), (0, 1, r0, 1^sign0),
                 (1, 1, r1, sign1), (1, 2, r1, 1^sign1))
        joint = Counter()
        for ts in product(range(4), repeat=3):
            for hs in product((0, 1), repeat=2):
                for coins in product((0, 1), repeat=4):
                    record = []
                    for (p, c, r, sign), coin in zip(edges, coins):
                        plane = (ts[c] >> r & 1) ^ hs[p] ^ sign ^ 1
                        record.append((plane << r) | (coin << (1-r)))
                    joint[tuple(record), ts[1]] += 1
        assert len(joint) == 4**5 and set(joint.values()) == {4}
        posteriors += len(joint)
    print(f"{controls} signed projection equations, {posteriors:,} fully conditioned root masses")


def finite_source(rng):
    statuses = []
    for n, layers in ((28, 1), (31, 2), (67, 4)):
        rows = planted_rows(n, layered_host(n, layers, rng), rng)
        received, _ = transformed(rows, rng)
        model = ExteriorComponents(received)
        problem = TypedTwoSiteExteriors(model)
        assert nx.is_connected(model.interaction)
        solution = problem.solution()
        assert solution is not None
        assert solve_gf2([*problem.equations(), *((1 << (i+2), 0) for i in problem.component_index.values())]) is None
        phases = [problem.read_phase(solution, shift) for shift in product((0, 1), repeat=2)]
        assert all(v == loss(received, word) == 0 for v, word in phases)
        assert len({tuple(word[s] for s in sorted(model.pivots)) for _, word in phases}) == 4
        maxima = problem.corner_maxima()
        costs = []
        for _ in range(12):
            menus = {c: rng.sample(list(product((0, 1), repeat=2)), 3) for c in model.sites}
            cost, restricted = problem.witness(menus)
            assert 8*cost <= maxima and cost == loss(received, restricted)
            assert all(tuple(restricted[v] for v in sites) in menus[c] for c, sites in model.sites.items())
            costs.append(cost)
        statuses.append((len(rows), maxima, min(costs), max(costs)))
    print(f"ordinary rows, maximum corner counts and restricted scores {statuses}")


def native_checks(rng):
    rows = planted_rows(29, layered_host(29, 1, rng), rng)
    status = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, _ = transformed([row for block in blocks for row in block], rng)
        word = native_projected_word(received)
        assert word is not None and set(word) == {abs(v) for row in received for v in row}
        assert loss(received, word) == 0
        status.append((len(word), len(received)))
    print(f"complete switched microscopic words, site and row counts {status}")


def infeasible_fixture(rng):
    rows = planted_rows(28, layered_host(28, 2, rng), rng)
    model = ExteriorComponents(rows)
    original = TypedTwoSiteExteriors(model)
    assert original.witness()[0] == 0
    for k in (1, 9, 53):
        changed = list(rows)
        for i in rng.sample([i for i, row in enumerate(rows) if abs(row[1]) <= 56], k):
            p, a, b = changed[i]
            changed[i] = p, -a, -b
        probe = TypedTwoSiteExteriors(ExteriorComponents(changed))
        assert probe.witness() is None
    return len(rows)


if __name__ == "__main__":
    rng = Random(712149)
    local_identities()
    finite_source(rng)
    native_checks(rng)
    print(f"three inconsistent projection systems on {infeasible_fixture(rng):,} rows per input")
