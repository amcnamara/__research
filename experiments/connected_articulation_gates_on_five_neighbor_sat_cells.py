"""Connected positive and frustrated physical gate chains with private Hall-deficient tiles."""

from random import Random

from check_physical_sat_matches_against_two_old_center_rules import centered_block
from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from check_words_at_growing_physical_sat_matching_deficiency import chain_requests


def articulation_requests(links, tiles, *, frustrated=False, torus_side=0, torus_seed=25119):
    if links < 1 or tiles < 1:
        raise ValueError("at least one implication and one tile are required")
    if torus_side and torus_side < 3:
        raise ValueError("a square torus needs at least three sites on a side")
    header, first_port, other_port = centered_block()
    rows = list(header[:18])
    last = max(abs(lit) for row in rows for lit in row)

    def fresh():
        nonlocal last
        last += 1
        return last

    def copy(template):
        names = {v: fresh() for v in sorted({abs(lit) for row in template for lit in row})}
        return [tuple(names[abs(lit)] if lit > 0 else -names[abs(lit)] for lit in row)
                for row in template], names

    def free_row(*lits):
        return (*lits, *(fresh() for _ in range(5-len(lits))))

    gates = [fresh() for _ in range(links+1)]
    template = physical_six()

    def puncture(exterior, double=None):
        core, _ = copy(template)
        first = core[0]
        singles = (*exterior, *first[len(exterior):3])
        rows.extend([(*singles, *(double or first[3:])), *core[1:]])

    puncture((gates[0],))
    for j in range(links):
        cycle = [fresh() for _ in range(6)]
        for i in range(6):
            term = tuple((1 if i%2 == 0 else -1)*v for v in (cycle[i], cycle[(i+1)%6]))
            if i < 2:
                puncture(((-gates[j], gates[j+1])[i],), term)
            else:
                port = -first_port if j == 0 and i == 2 else fresh()
                rows.append((port, fresh(), fresh(), *term))
    if frustrated:
        puncture((-gates[-1],))
    else:
        rows.append(free_row(-gates[-1]))

    dense = chain_requests(1, 0)
    previous = other_port
    for _ in range(tiles):
        block, names = copy(dense)
        rows.extend(block)
        # The distinct roots of names 3 and 5 each have one spare aligned use.
        # Every connector has a private singleton and is soluble for either endpoint.
        rows.append(free_row(-previous, -names[3]))
        previous = names[5]
    if torus_side:
        size = torus_side
        rng = Random(torus_seed)
        grid = {(i, j): (fresh(), fresh()) for i in range(size) for j in range(size)}
        positive = {p: set(rng.sample(range(4), 2)) for p in grid}
        for i, j in grid:
            corners = ((i, j), ((i+1)%size, j), (i, (j+1)%size), ((i+1)%size, (j+1)%size))
            literals = tuple(grid[p][0]*(1 if lane in positive[p] else -1)
                             for lane, p in enumerate(corners))
            paired = grid[corners[-1]][1]*rng.choice((-1, 1))
            rows.append((*literals, paired))
        rows.append(free_row(-previous, -grid[0, 0][0]))
    return tuple(rows), tuple(gates)
