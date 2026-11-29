"""Three-residue selector charts and finite Margulis changes at the regular torus sites."""

from itertools import product


CELLS = tuple(product(range(3), repeat=2))
CROSS = 484


def label(mask, site):
    r, c = site
    return (mask >> (3*(r % 3)+c % 3)) & 1


def move(site, axis, offset, sign, side=None):
    r, c = site
    if axis == 0:
        r += sign*(2*c+offset)
    else:
        c += sign*(2*r+offset)
    return (r, c) if side is None else (r % side, c % side)


def neighbors(site, side=None):
    return [move(site, axis, off, sign, side)
            for axis, off, sign in product(range(2), range(2), (1,-1))]


def strict_tables():
    uniform = [x for x in range(512) if all(sum(label(x,r) == label(x,s) for s in neighbors(r)) >= 5
                                             for r in CELLS)]
    pairs = []
    for pin, clause in product(uniform, repeat=2):
        halves = (pin,clause)
        for own, site in product(halves,CELLS):
            bit = label(own,site)
            local = sum(label(own,move(site,1,o,s)) == bit for o,s in product(range(2),(1,-1)))
            for sign in (1,-1):
                local += min(sum(label(table,move(site,0,o,sign)) == bit for o in (0,1))
                             for table in halves)
            if local < 5:
                break
        else:
            pairs.append(halves)
    return pairs


def minority(mask):
    return mask if mask.bit_count() <= 4 else 511^mask


def finite_change(mask, root, length=8, side=None):
    """A two-row strip or paired affine trees in the minority corner cells."""
    small = minority(mask)
    cells = [site for site in CELLS if label(small,site)]
    if (root[0] % 3,root[1] % 3) not in cells or len(cells) not in (2,3) or length < 2:
        raise ValueError("a minority root in a two- or three-residue chart is required")

    def shifted(x, axis, off, sign=1):
        return move(x,axis,off,sign,side)

    r,c = root[0] % 3, root[1] % 3
    if len(cells) == 2:
        axis = int(cells[0][0] == cells[1][0])
        fixed, changing = (r,c) if axis else (c,r)
        sign = (1-2*fixed)*(1-2*changing)
        edge = shifted(root,axis,1-fixed,sign)
        result = set()
        for _ in range(length):
            result.update((root,edge))
            root, edge = (shifted(point,axis,fixed) for point in (root,edge))
        return result

    if (r,1-c) not in cells or (1-r,c) not in cells:
        raise ValueError("the three-residue root must be the corner meeting both arms")
    sign = (1-2*r)*(1-2*c)
    delta = 3*(1-2*c)
    mate = (root[0]+delta,root[1]-2*sign*delta)
    centers = set()
    for first in (root,mate):
        spine = shifted(first,1,r,sign)
        for _ in range(length):
            centers.update((spine,shifted(spine,1,r,-sign)))
            spine = shifted(spine,0,c)
    return (centers | {shifted(x,1,1-r,sign) for x in centers}
            | {shifted(x,0,1-c,sign) for x in centers})


def cut_saving(mask, changed, side=None):
    """Old minus new disagreement incidences on edges leaving a toggled set."""
    return sum(1 if label(mask,x) != label(mask,y) else -1
               for x in changed for y in neighbors(x,side) if y not in changed)


def parent_obstruction():
    """Every complete two-generation binary parent tree touches a missing or an 8-vote cell."""
    checks = 0
    for mask in (27,CROSS):
        for root in CELLS:
            if not label(mask,root) or root == (2,2):
                continue
            for (axis,sign),(second,other) in product(product(range(2),(1,-1)),repeat=2):
                parents = [move(root,axis,j,sign,3) for j in (0,1)]
                grandparents = [move(p,second,j,other,3) for p in parents for j in (0,1)]
                assert any(not label(mask,p) or p == (2,2) for p in parents+grandparents)
                if mask == CROSS and all(label(mask,p) for p in parents+grandparents):
                    if (2,2) not in parents:
                        assert axis == second and (2,2) in grandparents
                checks += 1
    for axis,sign in product(range(2),(1,-1)):
        two = {move(move((2,2),axis,a,sign),axis,b,sign)
               for a,b in product(range(2),repeat=2)}
        assert len(two) == 3 and sum((r%3,c%3) != (2,2) for r,c in two) == 2
    return checks


def repaired_work(selectors, changed, raw, gates, rewards):
    """Matched pin/clause edits and a bounded local completion on the actual positive cycle."""
    from native_loss_after_pin_reversal import trailing_rows

    n = len(raw)
    updated = list(selectors)
    bits, gate, reward = list(raw), list(gates), list(rewards)
    for i in changed:
        updated[i] ^= 1
        bits[i] = updated[i]
        reward[i] = reward[i+n] = 0
    near = {(i-j)%n for i in changed for j in range(3)}
    for i in near:
        if updated[i]:
            bits[i] = 1
    affected = {(i-j)%n for i in near for j in range(3)}
    rows = trailing_rows(n)
    for i in affected:
        gate[i] = updated[i]*(1-bits[rows[i][0]])
    return updated,bits,gate,reward
