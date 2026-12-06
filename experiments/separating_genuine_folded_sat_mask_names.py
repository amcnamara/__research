"""Selected legal two-repetition rows with an unmarked overlap between two signed domains."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from random import Random

import networkx as nx

from odd_sat_prices_on_multiply_signed_scopes import equally_incompatible_cycles
from one_supported_opposition_triangle_per_old_clause import triangle_inventory


@dataclass
class HeldOrigins:
    frames: tuple
    axes: tuple
    source_rows: tuple
    # A retained original triangle edge fixes the chart gauge for each old variable.
    witness_edges: dict
    origins: dict
    shared: int
    changes: tuple
    indices: int


def hidden_overlap_inventory(seed, *, exchange=False):
    """Construct two signed moving domains and check each emitted target/pad transition."""
    rows = tuple(equally_incompatible_cycles(5, 1, multiple=True))
    first, second = rows[:2]
    axes = tuple(map(abs, first))
    assert first == axes and second == (-axes[0], axes[1], axes[2])
    frames, _, indices, owners = triangle_inventory(rows, seed, include_owners=True)
    graph = nx.Graph()
    for owner, frame in zip(owners, frames[::2], strict=True):
        for j, (a, b) in enumerate(zip(frame[::2], frame[1::2])):
            graph.add_edge(abs(a), abs(b), signed=(a, b), owner=owner, bank=int(j >= 15))
    anchors = {}
    for sites in nx.connected_components(graph):
        if len(sites) == 3:
            for _, _, data in graph.subgraph(sites).edges(data=True):
                anchors.setdefault(data['owner'], (data['signed'], data['bank']))
    assert set(owners) == anchors.keys()
    changes = []
    spellings = set()
    assert indices + 63 <= 512
    rng = Random(seed + 559)
    base = max(graph)
    labels = rng.sample(range(base + 1, base + 8), 7)
    shared = labels[0]
    origin = {}
    domain = {h: sum(1 << (x+8*y) for x, y in product(range(8), repeat=2)
                     if x != h and y != 0) for h in (0, 1)}
    site_gauge = {v: rng.getrandbits(1) for v in labels}
    fresh = base + 8

    def frame_literal(site, mask, universe, reverse):
        polarity = (mask != min(mask, universe ^ mask)) ^ site_gauge[site] ^ reverse
        return -site if polarity else site

    for group in range(2):
        h = group ^ int(exchange)
        universe = domain[h]
        vertices = labels[1+3*group:4+3*group]
        origin.update(dict.fromkeys(vertices, h))
        masks = {v: 0 for v in (*vertices, shared)}
        for x, y in product(range(8), repeat=2):
            if x == h or y == 0:
                continue
            first_diff = next(j for j in range(3) if (x^h) >> j & 1)
            colors = ((0, 0, 1), (0, 1, 1), (0, 1, 0))[first_diff]
            tag = int(x == (1 ^ h) and y <= 3)
            for v, c in zip(vertices, colors, strict=True):
                masks[v] |= (c ^ tag) << (x + 8*y)
        for v in vertices:
            outside = universe & ~domain[1^h]
            assert masks[v] & outside and (universe ^ masks[v]) & outside
        assert len({min(masks[v], universe ^ masks[v]) for v in vertices}) == 3
        target = [(vertices[j], vertices[(j+1)%3], j) for j in range(3)]
        target.extend((shared, v, 0) for v in vertices[:2])
        for a, b, axis in target:
            bank = 1 ^ (h >> axis & 1)
            forced = sum(1 << i for i in range(64) if universe >> i & 1 and (1 ^ (i >> axis & 1)) == bank)
            delta = masks[a] ^ masks[b]
            same = delta & forced == 0
            assert same or delta & forced == forced
            # The two folded representatives of the change both have weight at least two.
            changes.append(min(delta.bit_count(), (universe ^ delta).bit_count()))
            reverse = rng.getrandbits(1)
            arms = [[], []]
            arms[bank].append((frame_literal(a, masks[a], universe, reverse),
                               frame_literal(b, masks[b], universe, reverse ^ same)))
            donor, donor_bank = anchors[axes[axis]]
            arms[donor_bank].append(donor)
            # Each padding row lives on the same moving/spectator pair. Its signed
            # difference flips every forced point and leaves all optional points alone.
            pad_index = indices + 7
            for side, arm in enumerate(arms):
                whole_slice = sum(1 << i for i in range(64)
                                  if universe >> i & 1 and (1 ^ (i >> axis & 1)) == side)
                while len(arm) < 15:
                    m = rng.getrandbits(64) & universe
                    n = m ^ whole_slice
                    for index, mask in ((pad_index, m), (pad_index+1, n)):
                        spelling = min(mask, universe ^ mask), index
                        assert spelling not in spellings
                        spellings.add(spelling)
                    pad_index += 2
                    x, y = fresh, fresh + 1
                    fresh += 2
                    site_gauge[x], site_gauge[y] = rng.getrandbits(1), rng.getrandbits(1)
                    reverse = rng.getrandbits(1)
                    arm.append((frame_literal(x, m, universe, reverse), frame_literal(y, n, universe, reverse)))
                rng.shuffle(arm)
            frame = tuple(lit for arm in arms for pair in arm for lit in pair)
            assert len(set(map(abs, frame))) == 60
            frames.extend((frame, tuple(-lit for lit in frame)))
    # Target sites have seven distinct new indices. New pad sites have 56
    # distinct indices per star, reused only with different folded spellings.
    perm = dict(zip(range(1, fresh), Random(seed+199).sample(range(1, fresh), fresh-1), strict=True))
    def rename(v):
        return perm[abs(v)] if v > 0 else -perm[-v]
    frames = tuple(tuple(map(rename, frame)) for frame in frames)
    anchors = {v: (tuple(map(rename, edge)), side) for v, (edge, side) in anchors.items()}
    return HeldOrigins(frames, axes, rows, anchors, {perm[v]: h for v, h in origin.items()},
                       perm[shared], tuple(changes), indices + 63)
