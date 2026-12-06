"""Force the distinction between unweighted ordinary loss and realizable physical loss on real SAT cells."""

from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six


def gated_roots():
    template = physical_six()
    rows = []
    last = 0

    def fresh():
        nonlocal last
        last += 1
        return last

    def puncture(exterior, double=None):
        names = {v: fresh() for v in sorted({abs(lit) for row in template for lit in row})}
        core = [tuple(names[abs(lit)] if lit > 0 else -names[abs(lit)] for lit in row) for row in template]
        first = core[0]
        # Keep the H boundary at all remaining old ports. Replacing one or two singleton
        # options only removes options when those external literals are false.
        singles = (*exterior, *first[len(exterior):3])
        rows.append((*singles, *(double if double is not None else first[3:])))
        rows.extend(core[1:])

    s1, s2, fee = fresh(), fresh(), fresh()
    for gate in (s1, s2):
        x, y, z = fresh(), fresh(), fresh()
        for _ in range(2):
            puncture((gate,), (x, y))
        for _ in range(2):
            puncture((), (-x, -z))
        # Complete the missing-edge graph without any price on the last two terms.
        for term in (z, -y):
            rows.append((term, fresh(), fresh(), fresh(), fresh()))
        puncture((-gate,))
        puncture((-gate, fee))
    puncture((-fee,))
    return tuple(rows), (s1, s2, fee)


def lost_matching_ports(n):
    """Four congested cells lose one match per missing-edge root when its side clause is doubled."""
    if n < 1:
        raise ValueError("a positive number of units is needed")
    rows = []
    for j in range(n):
        x, y, z, a, b, c = range(20*j+1, 20*j+7)
        for i, pair in enumerate(((x, y), (x, y), (-x, -z), (-x, -z))):
            sign = 1 if i < 2 else -1
            rows.append((sign*a, sign*b, sign*c, *pair))
        start = 20*j+7
        rows.extend(((z, start, start+1, start+2, start+3),
                     (-y, start+4, start+5, start+6, start+7)))
    return tuple(rows)
