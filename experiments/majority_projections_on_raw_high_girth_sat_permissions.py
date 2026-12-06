"""A fixed positive projection of signed ternary permissions to a linear clause array."""

from itertools import product

from three_named_cells_in_a_proper_sat_permission_grid import permission_index


SHEETS = 11
FIRST_DIFFERENCES = 0xE9
LOCAL = tuple((a, (a+d) % SHEETS, (a+2*d) % SHEETS, FIRST_DIFFERENCES >> d & 1)
              for a in range(SHEETS) for d in range(SHEETS))


def child(v, label):
    return SHEETS*(v-1)+1+label


def sign_row(scope, forbidden):
    return tuple(-v if forbidden >> j & 1 else v for j,v in enumerate(scope))


def two_polarities(scopes):
    """One split for opposite corners of each line of a linear ternary host."""
    for j,scope in enumerate(scopes):
        for a,b,c,color in LOCAL:
            nodes = tuple(child(v,k) for v,k in zip(scope,(a,b,c)))
            yield 2*j+color, sign_row(nodes, 7*color)


def eight_corners(scope):
    """Three splits. The leaves retain the original row position and its forbidden corner."""
    def descend(nodes, owner, depth):
        if depth == 3:
            yield owner, sign_row(nodes, owner)
            return
        x,y,z = (SHEETS*(v-1)+1 for v in nodes)
        for a,b,c,color in LOCAL:
            yield from descend((x+a,y+b,z+c), owner | color << depth, depth+1)
    yield from descend(scope, 0, 0)


def majority(values):
    if len(values) != SHEETS:
        raise ValueError("expected one complete eleven-copy fiber")
    return sum(values) > SHEETS//2


def descend_word(bits, levels):
    """bits has one entry per name, starting at name 1; each round uses consecutive fibers."""
    for _ in range(levels):
        if len(bits) % SHEETS:
            raise ValueError("incomplete fiber inventory")
        bits = [majority(bits[i:i+SHEETS]) for i in range(0,len(bits),SHEETS)]
    return sum(int(bit) << j for j,bit in enumerate(bits))


def raw_coordinate_map(n, scope):
    """Sparse map; dense output positions outside this list have permission one."""
    owner_coords = [permission_index(n, sign_row(scope,p)) for p in range(8)]
    for p,row in eight_corners(scope):
        yield permission_index(n*SHEETS**3,row), owner_coords[p]


def fano_lines():
    return tuple(sorted({tuple(sorted((a,b,a ^ b))) for a,b in product(range(1,8), repeat=2)
                         if a != b}))


def permission_owner(n, old_scopes, row):
    """Query one final signed coordinate. None gives constant permission one."""
    block = SHEETS**3
    if len(row)!=3 or len({abs(v) for v in row})!=3 or any(not 1<=abs(v)<=n*block for v in row):
        raise ValueError("expected an ordinary final signed ternary")
    ordered = sorted(row,key=abs)
    full = [abs(v)-1 for v in ordered]
    scope = tuple(1+x//block for x in full)
    if len(set(scope))<3 or scope not in old_scopes:
        return None
    owner = 0
    for level,place in enumerate((SHEETS**2,SHEETS,1)):
        a,b,c = (x//place % SHEETS for x in full)
        d = (b-a)%SHEETS
        if c!=(b+d)%SHEETS:
            return None
        owner |= (FIRST_DIFFERENCES >> d & 1) << level
    if any((v<0)!=(owner >> j & 1) for j,v in enumerate(ordered)):
        return None
    return permission_index(n,sign_row(scope,owner))
