"""Join real five-on-four tiles twice and terminate them by two signed puncture ports."""

from random import Random

from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from check_words_at_growing_physical_sat_matching_deficiency import chain_requests


def two_port_requests(tiles, *, terminal=None, join_leaves=False, live_ports=False):
    if tiles < 2:
        raise ValueError("a double join requires at least two tiles")
    template = chain_requests(1, 0)
    rows = [tuple((8*i+abs(lit))*(1 if lit > 0 else -1) for lit in row)
            for i in range(tiles) for row in template]
    last = 8*tiles
    for i in range(tiles-1):
        if live_ports:
            left, right = 8*i, 8*(i+1)
            rows.append((-(left+5), -(left+7), -(right+1), -(right+3), -(right+4)))
        else:
            for outer, inner in ((5, 1), (7, 3)):
                rows.append((-(8*i+outer), -(8*(i+1)+inner), last+1, last+2, last+3))
                last += 3
    if join_leaves and terminal is None:
        raise ValueError("the leaf join applies to the punctured terminal")
    if terminal is not None:
        left, right = terminal
        if {abs(left), abs(right)} != {1, 3}:
            raise ValueError("the first tile exposes its sites one and three")
        protected = [tuple((last+abs(lit))*(1 if lit > 0 else -1) for lit in row) for row in physical_six()]
        rows.extend([(left, right, *protected[0][2:]), *protected[1:]])
        if join_leaves:
            # Each selected puncture site has one positive and one negative service
            # in a different leaf block. The new cell has an independent singleton.
            highest = max(abs(lit) for row in protected for lit in row)
            rows.append((last+164, last+436, highest+1, highest+2, highest+3))
    return tuple(rows)


def signed_chain(tiles, *, terminal=None, seed=26500, join_leaves=False, live_ports=False):
    from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests

    requests = two_port_requests(tiles, terminal=terminal, join_leaves=join_leaves, live_ports=live_ports)
    rows = regularize_pair_requests(requests).rows
    names = sorted({abs(lit) for row in rows for lit in row})
    rng = Random(seed)
    spell = {v: b*rng.choice((-1, 1)) for v, b in zip(names, rng.sample(names, len(names)))}
    return [tuple(spell[abs(lit)]*(1 if lit > 0 else -1) for lit in row) for row in rows]
