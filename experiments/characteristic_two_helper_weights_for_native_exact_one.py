"""Fixed product activities on every literal helper of the 19- and 25-row SAT printers."""

from functools import lru_cache
from itertools import product

from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms
from witness_probe_isolation import BinaryField


POINTS = ((1,0),(0,1),(1,1))
BAD = tuple(w for w in range(8) if w.bit_count() != 1)
SINGLETONS = (1,2,4)


def factor(field,*values):
    result = 1
    for value in values:
        result = field.multiply(result,value)
    return result


def transfer(field,weights,truth):
    """One actual guard step, with the new path site's activity included."""
    target,right,helper = weights[:3]
    hsum = helper[0] ^ helper[1]
    equal = field.multiply(right[1],hsum)
    if truth:
        different = equal
        equal ^= field.multiply(right[0],hsum)
    else:
        different = 0
        equal ^= field.multiply(right[0],helper[1])
    table = []
    for x in (0,1):
        row = []
        for y in (0,1):
            entry = field.multiply(different if x != y else equal,target[y])
            if len(weights) == 4:
                dec = weights[3]
                entry = field.multiply(entry,(dec[0] ^ dec[1]) if x != y else dec[1-x])
            row.append(entry)
        table.append(tuple(row))
    return tuple(table)


def advance(field,state,weights):
    left,right = state
    return tuple(field.multiply(left,weights[0][y]) ^ field.multiply(right,weights[1][y])
                 for y in (0,1))


def block_table(field,anchor,stages):
    vals = []
    for truth in range(8):
        state = (1-anchor,anchor)
        for j,weights in enumerate(stages):
            state = advance(field,state,transfer(field,weights,(truth >> j) & 1))
        vals.append(state[1-anchor])
    return tuple(vals)


def extension_field_weights(field,decorated,anchor=0,t=2):
    if t in (0,1) or t >= field.size:
        raise ValueError("choose a field element outside the prime field")
    odds = field.multiply(t,t) if decorated else t
    target = (1,odds)
    decoration = (1,t)
    if anchor:
        target = target[::-1]
        decoration = decoration[::-1]
    stages = []
    for j in range(3):
        y = target if j < 2 else (anchor,1-anchor)
        stages.append((y,(0,1),(0,1))+((decoration,) if decorated else ()))
    return tuple(stages)


@lru_cache(None)
def binary_blocks(decorated,anchor):
    """All fixed-anchor supports, with a realizable unary vector for each support."""
    field = BinaryField(1)
    # Prefix position k equals the little-endian word of the first j truth bits.
    states = {((1-anchor,anchor),):()}
    for j in range(3):
        target = POINTS if j < 2 else ((anchor,1-anchor),)
        choices = product(target,POINTS,POINTS,*((POINTS,) if decorated else ()))
        trans = {}
        for weights in choices:
            transitions = tuple(transfer(field,weights,b) for b in (0,1))
            trans.setdefault(transitions,weights)
        after = {}
        for state,history in states.items():
            for transitions,weights in trans.items():
                nxt = tuple(advance(field,v,matrix) for matrix in transitions for v in state)
                after.setdefault(nxt,history+(weights,))
        states = after
    outputs = {}
    for state,history in states.items():
        mask = sum(v[1-anchor] << j for j,v in enumerate(state))
        outputs.setdefault(mask,history)
    return outputs


def binary_macro(decorated,anchor,phases):
    """Find private weights retaining exactly the indicated local exact-one phases."""
    phases = frozenset(phases)
    if not phases <= set(SINGLETONS):
        raise ValueError("expected singleton phase masks")
    available = binary_blocks(decorated,anchor)
    stages = []
    for bad in BAD:
        needed = sum(1 << (w ^ bad) for w in phases)
        omit = sum(1 << w for w in SINGLETONS if w not in phases) if bad == 0 else 0
        hit = next((weights for mask,weights in available.items()
                    if mask & needed == needed and not mask & omit),None)
        if hit is None:
            return None
        stages.append(hit)
    return tuple(stages)


def macro_table(field,anchor,stages):
    profiles = [block_table(field,anchor,block) for block in stages]
    return tuple(factor(field,*(p[w ^ bad] for bad,p in zip(BAD,profiles))) for w in range(8))


def corrected_raw_weights(field,rows,macro,activities):
    """Absorb the inverse of each allowed port factor in its original literal coordinate."""
    if any(not macro[x] for x in SINGLETONS):
        raise ValueError("all three phases must survive")
    weights = [list(pair) for pair in activities]
    inv = [field.power(macro[1 << i],field.size-2) for i in range(3)]
    for row in rows:
        for i,v in enumerate(row):
            b = int(v > 0)
            current = weights[abs(v)-1]
            current[b] = field.multiply(current[b],inv[i])
    return tuple(map(tuple,weights))


class TernaryCells:
    """Connected cubic plane source with independent three-way choices on actual rows."""

    def __init__(self,host):
        r = len(host)
        uses = {v:iter(range(4*(v-1)+1,4*(v-1)+4)) for v in range(1,r+1)}
        rows = []
        self.fixed = []
        for v in range(r):
            a,b,c,s = range(4*v+1,4*v+5)
            rows.extend(((a,b,s),(b,c,s),(c,a,s)))
            self.fixed.extend((0,0,0,1))
        base = tuple(tuple(x+1 for x in row) for row in joined_prisms(2))
        self.cell_words = (780,1105,2188)
        self.kept = tuple(v for v in range(1,13) if v != 2)
        self.selectors = []
        for j,row in enumerate(host):
            attached = iter(next(uses[v]) for v in row)
            rename = {v:4*r+11*j+i for i,v in enumerate(self.kept,1)}
            self.selectors.append(len(rows)+6)
            for clause in base:
                rows.append(tuple(next(attached) if v == 2 else rename[v] for v in clause))
        self.rows = tuple(rows)
        assert all(next(it,None) is None for it in uses.values())

    def word(self,choices):
        if len(choices) != len(self.selectors):
            raise ValueError("expected one trit per cell")
        return tuple(self.fixed)+tuple((self.cell_words[c] >> (v-1)) & 1
                                        for c in choices for v in self.kept)
