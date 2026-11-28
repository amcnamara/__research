"""Exact physical and coupling controls for the packet-ordered passive sampler."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

import passive_packet_perfect_sample as sampler
from interior_selector_marginal import IDENTITY, W, bridge, mul, private
from sampler_local_views import mgg_edges
from signed_expander_passive_escape import tiny_ring


def subsets(sites):
    sites = tuple(sites)
    for marks in product(range(2), repeat=len(sites)):
        yield frozenset(i for i, use in zip(sites, marks) if use)


def components(ports, occupied):
    remaining, parts = set(occupied), set()
    while remaining:
        todo = [remaining.pop()]
        found = set(todo)
        while todo:
            neighbors = remaining.intersection(ports[todo.pop()])
            found.update(neighbors)
            remaining.difference_update(neighbors)
            todo.extend(neighbors)
        parts.add(frozenset(found))
    return frozenset(parts)


def literal_and_components():
    ring = sampler.PacketRing(2, [(0, 1)], 4, mgg_edges(2), 1, 1, 1)
    chart = [[0, 0] for _ in range(4)]
    for support in subsets(range(ring.cut_start)):
        x = sum(1 << v for v in support if v < 2)
        phase = int(len(support-set(range(2))) > 2)
        chart[x][phase] += ring.mass(support, True)
    other, entries = tiny_ring()
    assert chart == other

    rng = Random(917)
    disconnected = 0
    for _ in range(200):
        support = frozenset(rng.sample(range(len(ring.ports)), rng.randrange(1, 9)))
        parts = components(ring.ports, support)
        disconnected += int(len(parts) > 1)
        factors = [F(ring.mass(c), ring.reference) for c in parts]
        assert prod(factors) == F(ring.mass(support), ring.reference)
        cuts = {i for i in support if i >= ring.cut_start}
        assert ring.mass(support) <= F(3, ring.floor)**len(cuts) * ring.mass(support-cuts)
    assert disconnected > 0
    return entries, disconnected


def cut_expansion():
    ring = sampler.PacketRing(2, [(0, 1)], 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 1, 2, 2)
    tested = 0
    for fixed in [frozenset(), frozenset((0, 2, 4)), frozenset((1, 3, 5))]:
        terminals = [IDENTITY]
        for block in ring.blocks:
            _, tabs = ring.local_tables(block.kind, sampler.bits(fixed, block.sites))
            total = [[sum(tab[a][b] for tab in tabs) for b in range(3)] for a in range(3)]
            maps = [mul(total, con) for con in (ring.closed, ring.opened[int(block.kind == "probe")])]
            terminals = [mul(prefix, end) for prefix in terminals for end in maps]
        assert sum(sampler.trace(a) for a in terminals) == ring.mass(fixed, True)
        tested += len(terminals)
    return tested


def completion_atoms():
    rng, total = Random(631), 0
    for spacer in (1, 2):
        ring = sampler.PacketRing(2, [(0, 1)], 4, mgg_edges(2), 1, 1, spacer)
        for fixed in subsets(range(6)):
            probabilities = []

            def record(weights, source):
                i = original(weights, source)
                probabilities.append(F(weights[i], sum(weights)))
                return i

            original = sampler.weighted_index
            with patch.object(sampler, "weighted_index", record):
                x, tau, auxiliaries, colors = ring.complete(fixed, rng)
            fields = x+tau
            matrices = []
            extra = iter(auxiliaries)
            private_count = 0
            for block in ring.blocks:
                options = block.options(tuple(fields[i] for i in block.sites), 1, 1)
                pick = 2*next(extra)+next(extra) if block.kind == "work" else 0
                if block.kind == "reward":
                    pick = next(extra)
                for truth in options[pick]:
                    matrices.append(private(truth, probe=block.kind == "probe"))
                    matrices.extend(bridge(1) for _ in range(spacer-1))
                    matrices.append(bridge(1, int(block.kind == "probe")))
                    private_count += 1
            assert next(extra, None) is None and len(colors) == len(matrices)
            weight = prod(t[a][b] for t, a, b in zip(matrices, colors, colors[1:]+colors[:1]))
            denominator = ring.mass(fixed, True)*3**((spacer-1)*private_count)
            assert prod(probabilities) == F(weight, denominator)
            total += 1
    return total


def move(ports, state, instruction):
    erase, birth = instruction
    if erase is not None:
        return frozenset(c for c in state if erase not in c)
    if birth is not None:
        zone = sampler.closed_neighborhood(ports, birth)
        if not any(zone.intersection(c) for c in state):
            return state | {birth}
    return state


def coupling_check():
    ports = ((1,), (0, 2), (1, 3), (2, 4), (3,))
    m, degree, r = len(ports), 2, F(1, 32)
    states = [components(ports, s) for s in subsets(range(m))]
    polymers = sorted({c for s in states for c in s}, key=lambda c: (len(c), min(c)))

    def activity(c):
        return r**len(c)/(1+sum(c) % 3)

    weights = {s: prod(activity(c) for c in s) for s in states}
    maps = {(i, None): F(1, 2*m) for i in range(m)}
    for c in polymers:
        maps[None, c] = F(len(c), 2*m)*activity(c)
    maps[None, None] = 1-sum(maps.values())
    flows = defaultdict(F)
    for s in states:
        for instruction, prob in maps.items():
            flows[s, move(ports, s, instruction)] += weights[s]*prob
    for s, t in product(states, repeat=2):
        assert flows[s, t] == flows[t, s]

    def score(bound):
        unseen, maybe, certain = bound
        return len(unseen)+sum(map(len, maybe-certain))

    ratio = degree**2*r
    beta = (degree+1)*r*(1+ratio)/(1-ratio)**3
    rng, steps = Random(1447), 0
    for _ in range(32):
        bound = (set(range(m)), set(), set())
        images = list(states)
        for _ in range(32):
            expected = 0
            for op, prob in maps.items():
                nxt = tuple(part.copy() for part in bound)
                sampler.advance(ports, nxt, op)
                expected += score(nxt)*prob
            assert expected <= score(bound)*(1-(1-beta)/(2*m))
            op = rng.choice(tuple(maps))
            sampler.advance(ports, bound, op)
            images = [move(ports, s, op) for s in images]
            unseen, maybe, certain = bound
            for s in images:
                assert certain <= s and all(c in maybe or c <= unseen for c in s)
            steps += len(images)
    draws = [frozenset(sampler.perfect_gas(ports, activity, r, rng)) for _ in range(128)]
    assert all(s in weights for s in draws) and any(draws)
    return len(states)**2, steps, len(draws)


def original_bounds():
    r, degree = F(1, 128*W), 64
    ratio = degree**2*r
    beta = (degree+1)*r*(1+ratio)/(1-ratio)**3
    assert beta < F(1, 1000)
    for side in (4, 8):
        ring = sampler.PacketRing.double(side, 1, 1, 1)
        assert max(map(len, ring.ports)) <= 48 and len(ring.blocks) <= 6*ring.N
    return float(beta)

def physical_entry_point():
    # The single selector has to be zero under passive majority. Both reward
    # values, every ternary color, and the exceptional probe bridge remain live.
    ring = sampler.PacketRing(0, [], 1, [], 2, 1, 2)
    rng, observed = Random(1171), set()
    for _ in range(64):
        raw, tau, aux, colors = ring.sample(rng)
        assert raw == () and tau == (0,) and len(colors) == 9
        observed.add((aux[0], colors[0]))
    assert len(observed) == 6
    return 64


if __name__ == "__main__":
    atoms, factored = literal_and_components()
    print(f"Verified {atoms:,} microscopic words, {factored} disconnected supports, "
          f"{cut_expansion():,} boundary subsets and {completion_atoms()} joint completion atoms.")
    flow, paths, draws = coupling_check()
    print(f"Verified {flow:,} detailed balance comparisons, {paths:,} trajectory inclusions, "
          f"{draws} coupled draws, {physical_entry_point()} end-to-end physical draws "
          f"and original offspring coefficient {original_bounds():.9f}.")
