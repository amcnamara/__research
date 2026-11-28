"""An exact one-input winding editor with hard axis distance at most 2w+52."""

from fractions import Fraction as F
from math import comb, isqrt
from random import SystemRandom

from directed_walls_on_the_cold_torus import integer_pick
from interval_proposals_for_exact_winding_transport import FAST, IntervalWindingEditor, uniform_alternate
from near_double_width_winding_transport import COLD, STRAIGHT, best_interval, excess, lower_parent
from replica_exchange_on_four_row_winding_records import pinned
from straight_walls_on_the_cold_torus import column_defects
from transporting_all_speed_three_winding_records import (
    QUOTA, exception_height, is_fast_block, local_menu, local_path,
)


def budget_reduction(w):
    return w//(1 << 22)


def full_tiles(word):
    w = len(word)
    return [tuple(word[(8*i+j) % w] for j in range(9)) for i in range(w//8)]


def reserved(word):
    tiles = full_tiles(word)
    return sum(not is_fast_block(block) for block in tiles) <= len(tiles)//2048


def reversible_centers(x, height, parity):
    """Return the spin correction at mutually nonadjacent three-step reversals."""
    fixes = {}
    for i in range(1 if parity else 2, len(x)-1, 2):
        a, center, b = x[i-1:i+2]
        if a != b or center not in FAST or a not in FAST[center]:
            continue
        value = center ^ height
        bit = value if value.bit_count() == 1 else value ^ 15
        if bit.bit_count() == 1 and (center ^ a) & bit:
            fixes[i] = bit
    return fixes


def switched_parent(x, base, uniform, cost, gain, budget):
    inside = best_interval(cost, gain, budget+12)
    raw = tuple(uniform[j] if j in inside else z for j, z in enumerate(base))
    start = next((j for j in inside if (j-1) % len(x) not in inside), 0)
    return pinned(raw), (start, len(inside), 15 if raw[0] & 1 else 0)


def certified_parent(x, sector, reduction=None):
    x = pinned(x)
    w = len(x)
    shave = budget_reduction(w) if reduction is None else reduction
    score = excess(x, sector)
    if 2*score <= w-shave or (sector == 1 and reserved(x)):
        raise ValueError("the generic parent is defined only on high unreserved records")
    if 2*score <= w:
        return (0,)*w, None
    if sector == 0:
        return lower_parent(x, 0, divisor=None, shave=shave), None
    masks = [column_defects(z, 1) for z in x]
    joins = [(a^b).bit_count() for a, b in zip(x, (*x[1:], x[0]))]
    uniform, cost = uniform_alternate(masks, joins, score)
    budget = w-shave+32
    if sum(cost) <= budget:
        return uniform, None
    height = max(STRAIGHT, key=lambda h: sum(bool(mask & column_defects(h, 1)) for mask in masks))
    baseline = tuple(z ^ height for z in x)
    row = column_defects(height, 1)
    gain = [c+2*int(not mask & row) for c, mask in zip(cost, masks)]
    parent, _ = switched_parent(x, baseline, uniform, cost, gain, budget)
    if 60*(score-excess(parent, 0)) >= w:
        return parent, None

    best_score = None
    best = None
    for height in STRAIGHT:
        row = column_defects(height, 1)
        for parity in (0, 1):
            flips = reversible_centers(x, height, parity)
            limit = (w-shave)//2
            if len(flips) > limit:
                flips = dict(list(flips.items())[:limit])
            base = tuple(z ^ height ^ flips.get(j, 0) for j, z in enumerate(x))
            incident = [int(i in flips or (i+1) % w in flips) for i in range(w)]
            adjusted_cost = [c-u for c, u in zip(cost, incident)]
            adjusted_gain = [c+2*int(not mask & row)-u-2*int(i in flips)
                             for i, (c, mask, u) in enumerate(zip(cost, masks, incident))]
            candidate, label = switched_parent(x, base, uniform, adjusted_cost, adjusted_gain,
                                               budget-2*len(flips))
            drop = score-excess(candidate, 0)
            merit = 256*drop-3*len(flips)
            if best_score is None or merit > best_score:
                best_score = merit
                best = (candidate, (height, parity, *label))
    parent, label = best
    return parent, None if 60*(score-excess(parent, 0)) >= w else label


def predicted_step(previous, current):
    if previous not in FAST or current not in FAST[previous]:
        return None
    return next(z for z in FAST[current] if z != previous)


def possible_marks(baseline, inside, height, parity):
    marked = []
    for i in range(1 if parity else 2, len(baseline)-1, 2):
        if i in inside:
            continue
        a, middle, b = baseline[i-1:i+2]
        if (i-1 in inside or i+1 in inside or
                (a == b and a in FAST and middle in (height, height ^ 15)
                 and (a^middle).bit_count() == 2)):
            marked.append(i)
    return marked


def reversal_probe(parent, label, rng):
    """A labelled interior and outside reconstruction, with its exact probability."""
    height, parity, start, length, offset = label
    w = len(parent)
    inside = {(start+j) % w for j in range(length)}
    child = [y ^ height ^ offset for y in parent]
    marks = possible_marks(child, inside, height, parity)
    for i in marks:
        child[i] ^= (0, 1, 2, 4, 8)[rng.randrange(5)]
    previous = current = None
    counts = {}
    for j in range(length):
        if current not in FAST:
            value = rng.randrange(16)
            numerator, denominator = 1, 16
        else:
            predicted = predicted_step(previous, current)
            if predicted is None:
                coin = rng.randrange(65536)
                value = coin if coin < 16 else FAST[current][(coin-16)//32760]
                numerator = 32761 if value in FAST[current] else 1
            else:
                # Sixteen elementary coins produce uniform noise. Thirty-two produce a reversal.
                coin = rng.randrange(65536)
                value = coin if coin < 16 else previous if coin < 48 else predicted
                numerator = 65489 if value == predicted else 33 if value == previous else 1
            denominator = 65536
        child[(start+j) % w] = value
        pair = numerator, denominator
        counts[pair] = counts.get(pair, 0)+1
        previous, current = current, value
    p = F(1, 5**len(marks))
    for (numerator, denominator), n in counts.items():
        p *= F(numerator, denominator)**n
    return tuple(child), p


def reserved_decode(source, endpoints, tail, reduction=None):
    """Invert a guessed exceptional set on full tiles and the short remaining tail."""
    w = len(source)
    m, remainder = divmod(w, 8)
    shave = budget_reduction(w) if reduction is None else reduction
    if len(tail) != max(0, remainder-1) or any(source[8*m:]):
        return None
    blocks = []
    for i in range(m):
        block = source[8*i:8*i+8]
        if block[0]:
            return None
        if i in endpoints:
            a, b = endpoints[i]
            h = exception_height(a, b)
            path = (a, *(v ^ h for v in block[1:]), b)
            if is_fast_block(path):
                return None
        else:
            key = sum(v << (4*j) for j, v in enumerate(block[1:]))
            label = local_menu(i < (shave+1)//2)[1].get(key)
            if label is None:
                return None
            path = local_path(*label)
        blocks.append(path)
    if blocks[0][0] & 1 or any(a[-1] != b[0] for a, b in zip(blocks, blocks[1:])):
        return None
    if not remainder and blocks[-1][-1] != blocks[0][0]:
        return None
    flat = tuple(v for block in blocks for v in block[:-1])
    return flat+((blocks[-1][-1], *tail) if remainder else ())


class CompactColdStrip:
    """Sixteen-state exact cold transfer with checkpoints of its periodic return columns."""

    def __init__(self, width, sector):
        self.width = width
        self.starts = tuple(range(0, 16, 2))
        self.vertical = tuple(256*(4-column_defects(x, sector).bit_count()+sector) for x in range(16))
        self.stride = isqrt(width)+1
        self.checkpoints = {}
        root_weights = []
        for root in self.starts:
            v = tuple(int(j == root) for j in range(16))
            rows = [v]
            for k in range(1, width+1):
                v = self.advance(v)
                if k % self.stride == 0:
                    rows.append(v)
            self.checkpoints[root] = rows
            root_weights.append(v[root])
        self.root_weights = tuple(root_weights)
        self.total = sum(root_weights)

    def advance(self, values):
        v = list(values)
        for bit in (1, 2, 4, 8):
            for i in range(16):
                if i & bit:
                    continue
                j = i ^ bit
                x, y = v[i], v[j]
                v[i], v[j] = (x << 256)+y, x+(y << 256)
        return tuple(z << shift for z, shift in zip(v, self.vertical))

    def draw(self, rng):
        root = self.starts[integer_pick(self.root_weights, rng)]
        path = [root]
        chunk_number = None
        for k in range(self.width-1, 0, -1):
            chunk, offset = divmod(k, self.stride)
            if chunk != chunk_number:
                chunk_number = chunk
                rows = [self.checkpoints[root][chunk]]
                for _ in range(offset):
                    rows.append(self.advance(rows[-1]))
            current = path[-1]
            weights = [z << (256*(4-(current ^ y).bit_count())) for y, z in enumerate(rows[offset])]
            path.append(integer_pick(weights, rng))
        return tuple(path)


class DoubleWidthEditor(IntervalWindingEditor):
    def __init__(self, width):
        if type(width) is not int or width < 128:
            super().__init__(width)
            return
        self.width = width
        self.atoms = 1 << (4*width-1)
        self.strips = tuple(CompactColdStrip(width, s) for s in (0, 1))
        self.partition = (F(self.strips[0].total, self.strips[1].total), F(1))
        m = width//8
        self.subset_counts = [comb(m, k) for k in range(m//2048+1)]
        self.subsets = sum(self.subset_counts)

    def parent(self, cols, sector):
        if self.width < 128:
            return super().parent(cols, sector)
        return certified_parent(cols, sector)[0]

    def reserved_child(self, source, rng):
        w = self.width
        m, remainder = divmod(w, 8)
        choice = rng.randrange(self.subsets)
        k = 0
        while choice >= self.subset_counts[k]:
            choice -= self.subset_counts[k]
            k += 1
        ends = {i: (rng.randrange(16), rng.randrange(16)) for i in rng.sample(range(m), k)}
        tail = tuple(rng.randrange(16) for _ in range(max(0, remainder-1)))
        x = reserved_decode(source, ends, tail)
        if x is None:
            return None
        scale = 2*self.subsets*256**k*16**len(tail)
        p = scale*self.partition[0]*COLD**(excess(x, 1)-excess(source, 0))/QUOTA**(m-k)
        assert 0 < p <= F(1, 4)
        return x if rng.randrange(p.denominator) < p.numerator else None

    def generic_child(self, parent, sector, rng):
        w = self.width
        label = None
        if rng.randrange(2) == 0:
            bits = rng.getrandbits(4*w-1) << 1
            child = tuple((bits >> (4*j)) & 15 for j in range(w))
            probe_probability = F(1, 4*self.atoms)
        else:
            if sector:
                return None
            label = (rng.choice(STRAIGHT), rng.randrange(2), rng.randrange(w), rng.randrange(w+1),
                     15*rng.randrange(2))
            child, interior = reversal_probe(parent, label, rng)
            if child[0] & 1:
                return None
            probe_probability = interior/(64*w*(w+1))
        other = 1-sector
        score = excess(child, other)
        if 2*score <= w-budget_reduction(w) or (other == 1 and reserved(child)):
            return None
        if certified_parent(child, other) != (parent, label):
            return None
        drop = score-excess(parent, sector)
        assert 150000*drop >= w
        p = COLD**drop*self.partition[sector]/(self.partition[other]*probe_probability)
        assert 0 < p <= F(1, 4)
        return child if rng.randrange(p.denominator) < p.numerator else None

    def incoming(self, cols, sector, rng=None):
        if self.width < 128:
            return super().incoming(cols, sector, rng)
        rng = SystemRandom() if rng is None else rng
        first = None
        odd = False
        while True:
            leaf = rng.randrange(2) == 0
            if leaf:
                child = self.reserved_child(cols, rng) if sector == 0 else None
            else:
                child = self.generic_child(cols, sector, rng)
            if child is None:
                return first if odd else None
            if first is None:
                first = child
            odd = not odd
            if leaf:
                return first if odd else None
            cols, sector = child, 1-sector

    def is_low(self, cols, sector):
        return 2*excess(cols, sector) <= self.width-budget_reduction(self.width)
