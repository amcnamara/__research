"""Connected exact-degree-five sources forcing two real terms of a six-cycle."""

from check_physical_sat_matches_against_two_old_center_rules import centered_block
from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from check_words_at_growing_physical_sat_matching_deficiency import chain_requests


def cyclic_requests(forced, neutral, *, incompatible=False):
    """A forced unit has two independent copies of the punctured 404-cell boundary."""
    if forced < 1 or neutral < 0:
        raise ValueError("require a positive number of forced units and nonnegative neutral units")
    block, dense_link, cycle_link = centered_block()
    rows = list(block[:18])
    last = max(abs(v) for row in rows for v in row)

    def fresh():
        nonlocal last
        last += 1
        return last

    def rename(local_rows, shared=None):
        spelling = dict(shared or {})
        for v in sorted({abs(lit) for row in local_rows for lit in row}):
            if v not in spelling:
                spelling[v] = fresh()
        return [tuple(spelling[abs(lit)] * (1 if lit > 0 else -1) for lit in row) for row in local_rows]

    # One dense tile keeps the older aligned deficiency over one even in the
    # smallest paired control. Its chosen physical alias has three prior uses.
    rows.extend(rename(chain_requests(1, 0), {3: -dense_link}))
    template = physical_six()
    prior_link = None
    forced_indices = []
    for unit in range(forced + neutral):
        if unit >= forced and (unit-forced) % 2:
            x, y = fresh(), fresh()
            terms = [(x, y), (-x, -y), (x,), (-x,), (y,), (-y,)]
        else:
            names = [fresh() for _ in range(6)]
            terms = [tuple((1 if i % 2 == 0 else -1)*v for v in (name, names[(i+1) % 6]))
                     for i, name in enumerate(names)]
        next_link = fresh()
        wanted = (0, 1 if incompatible else 3) if unit < forced else ()
        target = []
        for i, term in enumerate(terms):
            if i in wanted:
                core = rename(template)
                rows.extend(core[1:])
                singles = core[0][:3]
                target.append(len(rows))
            else:
                if i == 2 and unit == 0:
                    port = -cycle_link
                elif i == 4 and prior_link is not None:
                    port = -prior_link
                elif i == 5:
                    port = next_link
                else:
                    port = fresh()
                singles = (port, fresh(), fresh())
            if len(term) == 2:
                rows.append((*singles, *term))
            else:
                rows.append((term[0], *singles, fresh()))
        if target:
            forced_indices.append(tuple(target))
        prior_link = next_link
    assert len(rows) == 812*forced + 6*neutral + 23
    return tuple(rows), tuple(forced_indices)
