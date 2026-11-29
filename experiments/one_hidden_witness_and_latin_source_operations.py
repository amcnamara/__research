"""A signed outlier on identical scopes, its exact probe price, and a native Latin operation."""

from fractions import Fraction as F
from itertools import combinations, product
from random import SystemRandom

from passive_packet_perfect_sample import coin
from signed_pair_summaries_on_affine_sat import clauses_for


def outlier_word(base_sites, cells, tag):
    if not 0 <= tag < 1 << cells:
        raise ValueError("the outlier tag must fit in the printed cells")
    return sum((1+2*((tag >> i) & 1)) << (base_sites+6*i) for i in range(cells))


def outlier_source(base_sites, base_clauses, cells, tag):
    """On a homogeneous base the only additional witness has all active flags set."""
    if not 1 <= base_sites <= cells or cells < 3 or not 0 <= tag < 1 << cells:
        raise ValueError("the ring must have at least three cells and cover every base site")
    rows = list(base_clauses)
    for i in range(cells):
        active, output, pad, u, v, w = range(base_sites+6*i+1, base_sites+6*i+7)
        following = base_sites+6*((i+1) % cells)+1
        scopes = list(combinations((pad,u,v,w),3)) + [(active,following,pad)]
        rows.extend(clauses_for(scopes,0))
        rows.append((-output,active,pad))
        rows.append((-active,output if tag >> i & 1 else -output,pad))
        if i < base_sites:
            rows.append((-active,-(i+1),pad))
    return base_sites+6*cells, tuple(rows)


def read_tag_literal(rows, base_row_count, base_sites, cell):
    """Read the one literal that distinguishes this cell's two signs in the actual print."""
    index = base_row_count+22*cell+min(cell,base_sites)+21
    literal = rows[index][1]
    if abs(literal) != base_sites+6*cell+2:
        raise ValueError("the supplied rows do not have the registered cell ordering")
    return int(literal > 0)


class OutlierCorrection:
    """Minimize guide draws under hard classical sign-read and point-query caps."""

    def __init__(self, base_sites, cells, witness_count, sign_reads, point_probes):
        if base_sites < 1 or cells < max(3,base_sites) or witness_count < 2:
            raise ValueError("expected a covered positive-size common base")
        if not 0 <= sign_reads <= cells or point_probes < 0:
            raise ValueError("invalid literal-read or score budget")
        self.base_sites = base_sites
        self.cells = cells
        self.reads = sign_reads
        self.remaining = 1 << (cells-sign_reads)
        self.probes = min(point_probes,self.remaining-1)
        self.identify = self.probes == self.remaining-1
        self.coverage = F(1) if self.identify else F(self.probes,self.remaining)
        self.target = F(1,witness_count)

    def guide_price(self, rare_probability):
        if not 0 < rare_probability <= 1:
            raise ValueError("the guide must assign positive mass to its outlier")
        return max(0,self.target-self.coverage)/F(rare_probability)

    def inspect(self, read, point_test, rng):
        prefix = sum(read(i) << i for i in range(self.reads))
        start = rng.randrange(self.remaining)
        for j in range(self.probes):
            high = (start+j) % self.remaining
            word = outlier_word(self.base_sites,self.cells,prefix | (high << self.reads))
            if point_test(word):
                return word
        if self.identify:
            last = (start+self.probes) % self.remaining
            return outlier_word(self.base_sites,self.cells,prefix | (last << self.reads))
        return None

    def draw(self, common_draw, guide_draw, read, point_test, rng=None):
        rng = SystemRandom() if rng is None else rng
        if self.coverage:
            if self.coverage >= self.target and not coin(self.target/self.coverage,rng):
                return common_draw(rng)
            found = self.inspect(read,point_test,rng)
            if found is not None:
                return found
        if self.target > self.coverage and coin((self.target-self.coverage)/(1-self.coverage),rng):
            while True:
                proposed = guide_draw(rng)
                if proposed >> self.base_sites & 1:
                    return proposed
        return common_draw(rng)


def steiner(x, y):
    """The line through two different nonzero binary three-vectors gives the third point."""
    return x if x == y else x ^ y


class LatinSource:
    """One-hot ternary parity coordinates times a repeated three-bit Fano-plane point."""

    def __init__(self, trits, equations, repeats):
        if trits < 1 or repeats < 2:
            raise ValueError("expected positive trit count and at least two Fano copies")
        self.trits, self.repeats = trits, repeats
        self.equations = tuple(tuple(eq) for eq in equations)
        self.sites = 3*(trits+repeats)
        rows = []
        for i in range(trits):
            for corner in range(8):
                if corner.bit_count() != 1:
                    rows.append(tuple(-(3*i+j+1) if corner >> j & 1 else 3*i+j+1 for j in range(3)))
        for eq in self.equations:
            if len(eq) != 3 or len({i for i,_ in eq}) != 3:
                raise ValueError("every ternary check needs three distinct trits")
            if any(not 0 <= i < trits or c % 3 == 0 for i,c in eq):
                raise ValueError("invalid ternary coefficient or coordinate")
            for values in product(range(3),repeat=3):
                if sum(c*v for (_,c),v in zip(eq,values)) % 3:
                    rows.append(tuple(-(3*i+v+1) for (i,_),v in zip(eq,values)))
        for j in range(repeats):
            start = 3*(trits+j)+1
            following = 3*(trits+(j+1) % repeats)+1
            rows.append((start,start+1,start+2))
            for i in range(3):
                pad = start+(i+1) % 3
                rows.extend(((-start-i,following+i,pad),(-start-i,following+i,-pad)))
        # Exactly-one on the first trit makes this connecting clause true for all Fano symbols.
        rows.append((-1,-2,3*trits+1))
        self.rows = tuple(rows)

    def encode(self, values, symbol):
        if len(values) != self.trits or not 1 <= symbol <= 7 or any(v not in (0,1,2) for v in values):
            raise ValueError("invalid ternary word or Fano point")
        head = sum(1 << (3*i+v) for i,v in enumerate(values))
        tail = sum(symbol << (3*(self.trits+j)) for j in range(self.repeats))
        return head | tail

    def decode(self, word):
        if not 0 <= word < 1 << self.sites:
            raise ValueError("the word lies outside the declared Boolean sites")
        chunks = [(word >> (3*i)) & 7 for i in range(self.trits)]
        tail = [(word >> (3*(self.trits+j))) & 7 for j in range(self.repeats)]
        if any(x not in (1,2,4) for x in chunks) or not tail[0] or len(set(tail)) != 1:
            raise ValueError("the word has a malformed named symbol")
        return tuple(x.bit_length()-1 for x in chunks), tail[0]

    def combine(self, left, right):
        a, x = self.decode(left)
        b, y = self.decode(right)
        return self.encode(tuple((u-v) % 3 for u,v in zip(a,b)),steiner(x,y))


def ternary_partition_source(primary, rng):
    """Expand three partitions into six-trit checks and connect every consecutive primary pair."""
    if primary < 6 or primary % 6:
        raise ValueError("the primary count must be a positive multiple of six")
    equations = []
    next_trit = primary
    for _ in range(3):
        order = rng.sample(range(primary),primary)
        for start in range(0,primary,6):
            a,b,c,d,e,f = order[start:start+6]
            u,v,w = range(next_trit,next_trit+3)
            next_trit += 3
            equations.extend((((a,1),(b,1),(u,-1)),((u,1),(c,1),(v,-1)),
                              ((v,1),(d,1),(w,-1)),((w,1),(e,1),(f,1))))
    for a in range(primary-1):
        equations.append(((a,1),(a+1,1),(next_trit,-1)))
        next_trit += 1
    return LatinSource(next_trit,equations,primary)
