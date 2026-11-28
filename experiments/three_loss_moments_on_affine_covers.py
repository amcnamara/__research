"""Linear ordinary clause scopes with no Berge triangle, and connected even-sheet source lifts."""

from itertools import product

from signed_pair_summaries_on_affine_sat import clauses_for


def progression_scopes(digits):
    """One proper ordinary triple for each start and each no-carry ternary difference."""
    side = 3**digits
    steps = [sum(x*3**j for j,x in enumerate(bits)) for bits in product((0,1),repeat=digits)]
    return side, tuple((1+i, 1+side+(i+d)%side, 1+2*side+(i+2*d)%side)
                       for i in range(side) for d in steps)


def lifted_rows(side, scopes, corners, sheets, *, perfect, twist_indices=(0,)):
    """Cyclic cover of the signed ordinary body with a fresh intact parity equation at each A name."""
    twists = frozenset(twist_indices)
    if sheets < 2 or sheets % 2 or len(scopes) != len(corners) or any(i not in range(len(scopes)) for i in twists):
        raise ValueError("use an even sheet count and one forbidden corner per scope")
    def name(v, sheet):
        return (v-1)*sheets+(sheet % sheets)+1
    rows = []
    for index, (scope, corner) in enumerate(zip(scopes,corners)):
        if corner not in range(8):
            raise ValueError("ordinary corners are three-bit integers")
        shift_b = ((corner ^ (corner >> 1) ^ 1) & 1) if perfect else 0
        # The d=0 and d=1 A-to-C incidences contain a cycle through this port.
        shift_c = int(index in twists)
        for sheet in range(sheets):
            names = (name(scope[0],sheet), name(scope[1],sheet+shift_b), name(scope[2],sheet+shift_c))
            rows.append(tuple(-v if corner >> j & 1 else v for j,v in enumerate(names)))
    holds = [(name(i,s), name(3*side+i,s), name(4*side+i,s))
             for i in sorted({scope[0] for scope in scopes}) for s in range(sheets)]
    rows.extend(clauses_for(holds,0))
    return rows
