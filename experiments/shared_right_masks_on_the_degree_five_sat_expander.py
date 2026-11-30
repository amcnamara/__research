"""Genuine four-copy folded rows supported on the five incident clauses at each old site."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from connected_five_clause_folded_sat_fixture import numbered_rows


def shared_mask_inventory(seed=91843, *, one_clique=False, traps=True, rows=None, colors=None):
    """Return signed frames, an honest exterior, and the number of primary clause links."""
    if rows is None:
        rows = transversal_triples()
    if colors is None:
        colors = tuple((i+2*j) % 5 for i in range(5) for j in range(5))
    incident = defaultdict(list)
    for c, scope in enumerate(rows):
        for v in scope:
            incident[v].append(c)
    if (len(colors) != len(rows) or
            any(sorted(colors[c] for c in others) != list(range(5)) for others in incident.values())):
        raise ValueError("each old site must see all five clause colors")
    cliques = [incident[min(incident)]] if one_clique else list(incident.values())
    links = sorted(edge for clique in cliques for edge in combinations(sorted(clique), 2))
    if len(links) != len(set(links)):
        raise ValueError("the old scopes must be pair-linear")

    labels = tuple(product(range(1, 8), repeat=4))
    top = len(labels)-1
    domain = (1 << len(labels))-1
    holes = [labels.index((1, *(1 if color >> j & 1 else 2 for j in range(3)))) for color in range(5)]
    slices = [sum((sum((y[j+1] & 1) << j for j in range(3)) == color) << k
                  for k, y in enumerate(labels)) for color in range(5)]
    protocol = []
    rng = Random(seed)

    def token(c, truth_table, index, flip):
        canonical = min(truth_table, domain ^ truth_table)
        return (c, canonical, index), flip ^ (canonical != truth_table)

    for a, b in links:
        left_one = slices[colors[a]]
        frame = []
        for c, forced in ((a, domain ^ left_one), (b, left_one)):
            difference = domain ^ (1 << holes[colors[c]])
            assert difference & forced == forced and difference != domain
            for j in range(15):
                index = 30*colors[c]+2*j
                reverse = rng.randrange(2)
                frame.extend((token(c, 0, index, reverse),
                              token(c, difference, index+1, reverse)))
        protocol.append(frame)

    if traps:
        # Two genuine opposite targets on the same four indexed names in one chart.
        c = links[0][0]
        projected = [(y[1] & 1)+2*(y[2] & 1) for y in labels]
        masks = {a: sum((a >> value & 1) << k for k, value in enumerate(projected))
                 for a in (0, 2, 4, 6, 9, 10)}
        reserved = {0: 0, 10: 1, 2: 2, 4: 3}
        settings = [((0, 2, 0, 1), (4, 10, 0, 0)), ((0, 4, 0, 1), (2, 10, 0, 1))]
        for plus, minus in settings:
            frame, free = [], iter(range(4, 60))
            for j in range(30):
                first, second, s1, s2 = plus if j == 0 else minus if j == 15 else settings[0][j >= 15]
                diff = masks[first] ^ masks[second] ^ (domain if s1 ^ s2 else 0)
                forced = masks[9 if j < 15 else 6]
                assert diff & forced == forced and diff not in (0, domain)
                for mask, flip in ((first, s1), (second, s2)):
                    ix = reserved[mask] if j in (0, 15) else next(free)
                    frame.append(token(c, masks[mask], 30*colors[c]+ix, flip))
            protocol.append(frame)

    keys = sorted({key for frame in protocol for key, _ in frame})
    rng.shuffle(keys)
    sites = {key: (i, rng.randrange(2)) for i, key in enumerate(keys, 1)}
    honest = {i: (mask >> top & 1) ^ phase for (_, mask, _), (i, phase) in sites.items()}
    inventory = []
    for frame in protocol:
        assert len({key[2] for key, _ in frame}) == 60
        terms = tuple(-sites[key][0] if phase ^ sites[key][1] else sites[key][0] for key, phase in frame)
        inventory.extend(((terms, 1), (tuple(-v for v in terms), 1)))
    return inventory, honest, len(links)


def shared_mask_rows(seed=91843, *, one_clique=False, traps=True, copies=2):
    inventory, _, _ = shared_mask_inventory(seed, one_clique=one_clique, traps=traps)
    return numbered_rows(inventory, copies)
