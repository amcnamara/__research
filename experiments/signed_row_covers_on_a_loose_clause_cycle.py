"""Minimum query schedules and exact Fourier-cover transfers on a loose clause cycle."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache, reduce
from itertools import product
from math import gcd, isqrt

from microscopic_output_from_signed_row_queries import anchor_flip, native_packet, private_fields, signs
from passive_packet_perfect_sample import weighted_index


def schedule(n, shared, exclusive):
    """Return (row,3-bit mask) covering the requested characters exactly once."""
    if n < 3 or not 0 <= shared < 1 << n or not 0 <= exclusive < 1 << n:
        raise ValueError("expected two masks on a cycle of at least three clauses")
    candidates = []
    for seam in (0,1):
        states = {seam:(0,0)}
        for i in range(n):
            after = {}
            for prev,(cost,word) in states.items():
                for chosen in (0,1):
                    if i == n-1 and chosen != seam:
                        continue
                    if not chosen and (exclusive >> i & 1 or (not prev and shared >> i & 1)):
                        continue
                    val = (cost+chosen,word | (chosen << i))
                    if chosen not in after or val < after[chosen]:
                        after[chosen] = val
            states = after
        if seam in states:
            candidates.append(states[seam])
    _,selection = min(candidates)
    masks = [(exclusive >> i & 1) << 2 for i in range(n)]
    for i in range(n):
        if shared >> i & 1:
            if selection >> i & 1:
                masks[i] |= 1
            else:
                masks[(i-1)%n] |= 2
    return tuple((i,m) for i,m in enumerate(masks) if m)


def named_word(xs, ys, private, root, decorated):
    n = len(private)
    width = 10+3*int(decorated)
    flip = anchor_flip(decorated) if root else 0
    raw = sum((((xs >> i) & 1)+2*((ys >> i) & 1)) << (2*i) for i in range(n))
    return raw | (root << (2*n)) | sum((z^flip) << (2*n+1+i*width) for i,z in enumerate(private))


def mul(a,b):
    columns = tuple(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in columns] for row in a]


def add(a,b):
    return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]


def zeros(n):
    return [[0]*n for _ in range(n)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def power(a,n):
    value = eye(len(a))
    while n:
        if n & 1:
            value = mul(value,a)
        n >>= 1
        if n:
            a = mul(a,a)
    return value


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def marked_traces(steps):
    levels = [eye(len(steps[0][0]))]
    for zero,one in steps:
        after = [mul(levels[0],zero)]
        after.extend(add(mul(levels[j],zero),mul(levels[j-1],one)) for j in range(1,len(levels)))
        after.append(mul(levels[-1],one))
        levels = after
    return list(map(trace,levels))


def perron_insert(base, insertion, length=1, depth=22, precision=110):
    """Rational enclosure of l insertion r / (lambda^length l r), for nonnegative entries."""
    scale = max(map(max,base))
    unit = 1 << precision

    def rounded(matrix, steps, upper):
        denominator = scale**steps
        return [[(v*unit**steps + (denominator-1 if upper else 0))//denominator
                 for v in row] for row in matrix]

    terminal = []
    totals = []
    for upper in (False,True):
        b = rounded(base,1,upper)
        flank = power(b,depth)
        term = mul(mul(flank,rounded(insertion,length,upper)),flank)
        total = mul(mul(flank,power(b,length)),flank)
        terminal.append(sum(term,[]))
        totals.append(sum(total,[]))
    if min(totals[0]) <= 0:
        raise ValueError("denominator enclosure needs more precision or depth")
    return (min(F(x,y) for x,y in zip(terminal[0],totals[1])),
            max(F(x,y) for x,y in zip(terminal[1],totals[0])))


@cache
def amplitude_squares(cap, at_zero, at_one):
    """Squared Walsh coefficients, with one common scale for this site type."""
    left = 1 << (128*(cap-at_zero))
    right = 1 << (128*(cap-at_one))
    return (left+right)**2,(left-right)**2


class LooseCover:
    def __init__(self, decorated):
        packet = native_packet(decorated)
        weight = defaultdict(int)
        for z,row in enumerate(packet.weights):
            weight[private_fields(z,decorated)] += row[7]
        divisor = reduce(gcd,weight.values())
        self.fields = {d:w//divisor for d,w in weight.items()}
        self.decorated = decorated

    @cache
    def step(self, disagreement=0, field=None, shared=None, exclusive=None):
        """Two cover increments, ordinary mass, exceptional cycle, exclusive mark and fair cut."""
        zero,one = zeros(6),zeros(6)
        base,odd,y_mark,cut = (zeros(3) for _ in range(4))
        for d,weight in self.fields.items():
            if field is not None and d != field:
                continue
            u,v,w = d
            for previous in range(3):
                e,f = (u,previous) if disagreement else (u+previous,0)
                sh = amplitude_squares(4,e,f)
                ex = amplitude_squares(2,w,0)
                for s,a in product(range(2),repeat=2):
                    if (shared is not None and s != shared) or (exclusive is not None and a != exclusive):
                        continue
                    mass = weight*sh[s]*ex[a]
                    base[previous][v] += mass
                    if s and not a:
                        odd[previous][v] += mass
                    if a:
                        y_mark[previous][v] += mass
                    if e == f:
                        cut[previous][v] += mass
                    for prior in range(2):
                        omit = int(not a and not (s and prior))
                        transfer = zero if omit else one
                        transfer[2*previous+prior][2*v+omit] += mass
        return zero,one,base,odd,y_mark,cut

    def histogram(self, signs_at_links, filters=None):
        """Coefficients of the unnormalized projected mass, with optional per-row restrictions."""
        n = len(signs_at_links)
        if n < 3:
            raise ValueError("the loose cycle needs at least three clauses")
        filters = {} if filters is None else filters
        steps = []
        normal,exception = eye(3),eye(3)
        for i,twist in enumerate(signs_at_links):
            zero,one,base,odd,_,_ = self.step(twist,**filters.get(i,{}))
            steps.append((zero,one))
            normal,exception = mul(normal,base),mul(exception,odd)
        values = marked_traces(steps)
        values[(n+1)//2] += (-1 if n%2 == 0 else 1)*trace(exception)
        assert min(values) >= 0 and sum(values) == trace(normal)
        return values

    def rates(self, depth=45, precision=440):
        zero,one,base,_,marked,cut = self.step()
        balanced = add(zero,one)
        opts = dict(depth=depth,precision=precision)
        motif = ((0,0,1),(0,1,1),(0,0,1),(0,0,1))
        insert = reduce(mul,(self.step(field=f)[2] for f in motif))
        return {"positive":perron_insert(balanced,one,**opts),
                "exclusive":perron_insert(base,marked,**opts), "fair":perron_insert(base,cut,**opts),
                "motif":perron_insert(base,insert,length=4,**opts)}


def raw_assignment_rate(decorated, depth=22, precision=110):
    """Rate of the raw square-root projection assigning both x_i and y_i to row i."""
    raw = native_packet(decorated).raw_weights
    common = reduce(gcd,raw)
    h = tuple(v//common for v in raw)
    base = [[sum(h[a+2*b+4*y] for y in (0,1)) for b in (0,1)] for a in (0,1)]
    low,high = zeros(2),zeros(2)
    # Shift by an exact common dyadic square to enclose every product radical.
    factor = 1 << precision
    for a,b,previous_y in product(range(2),repeat=3):
        weights = [factor**2*h[a+2*x+4*previous_y]*h[x+2*b+4*y]
                   for x,y in product(range(2), repeat=2)]
        roots = list(map(isqrt,weights))
        low[a][b] += sum(roots)**2
        high[a][b] += sum(r+int(r*r != w) for r,w in zip(roots,weights))**2
    base = [[2*factor*v for v in row] for row in base]
    lo = perron_insert(base,low,2,depth,precision)[0]
    hi = perron_insert(base,high,2,depth,precision)[1]
    return 1-hi,1-lo


def phase_gain(ratio=1 << 128):
    def cover(mask):
        a,b,c = (mask >> j & 1 for j in range(3))
        return a+c+b*(1-a)*(1-c)
    heights = [ratio**y.bit_count() for y in range(8)]
    def numerator():
        return sum(cover(m)*sum(v*signs(m,y) for y,v in enumerate(heights))**2 for m in range(8))
    original = numerator()
    heights[2] *= -1
    return F(original-numerator(),8*sum(x*x for x in heights))


class ReferenceCycle:
    """Positive reference rotations for both raw and full preparations at arbitrary public signs."""

    def __init__(self, decorated, disagreements):
        self.twists = tuple(disagreements)
        self.n = len(self.twists)
        if self.n < 3 or any(b not in (0,1) for b in self.twists):
            raise ValueError("supply the reference sign disagreement at each shared variable")
        self.packet = native_packet(decorated)
        raw = self.packet.raw_weights
        common = reduce(gcd,raw)
        self.h = tuple(w//common for w in raw)
        self.columns = tuple(zip(*self.packet.weights))
        steps = [[[sum(self.h[self.corner(i,x,b,y)] for y in (0,1)) for b in (0,1)]
                  for x in (0,1)] for i in range(self.n)]
        self.suffix = [eye(2)]
        for step in reversed(steps):
            self.suffix.append(mul(step,self.suffix[-1]))
        self.suffix.reverse()

    def corner(self,i,left,right,leaf):
        return left+2*(right ^ self.twists[(i+1)%self.n])+4*leaf

    def choices(self,i,left,first):
        """Weights for the pair (x_(i+1),y_i) in lexicographic order."""
        return [self.h[self.corner(i,left,b,y)]*self.suffix[i+1][b][first]
                for b,y in product(range(2),repeat=2)]

    def draw(self,rng):
        first = weighted_index([self.suffix[0][b][b] for b in (0,1)],rng)
        xs = ys = 0
        private = []
        x = first
        for i in range(self.n):
            b,y = divmod(weighted_index(self.choices(i,x,first),rng),2)
            xs |= x << i
            ys |= y << i
            corner = self.corner(i,x,b,y)
            private.append(weighted_index(self.columns[corner],rng))
            x = b
        assert x == first
        return xs,ys,tuple(private)

    def raw_degree_histogram(self, precision):
        """Doubled finite transfer of the dyadic square-root raw state for assigned row masks."""
        roots = [isqrt(w << (2*precision)) for w in self.h]
        steps = []
        for i in range(self.n):
            zero,one = zeros(4),zeros(4)
            for x,xx,b,bb in product((0,1),repeat=4):
                heights = [roots[self.corner(i,x,b,y)] for y in (0,1)]
                paired = [roots[self.corner(i,xx,bb,y)] for y in (0,1)]
                plain = sum(heights)*sum(paired)
                all_masks = 4*sum(h*k for h,k in zip(heights,paired)) if x == xx else 0
                zero[2*x+xx][2*b+bb] = plain
                one[2*x+xx][2*b+bb] = all_masks-plain
            steps.append((zero,one))
        values = marked_traces(steps)
        assert min(values) >= 0
        return values


def segment_program(fields):
    """Rational local data for min tr(K rho), diag(rho)=weights/sum(weights).

    Fields are the effective magnitudes on y_0,x_1,y_1,...,y_(j-1).
    The computational matrix entry K[a,b] is kernel[a XOR b]/len(weights).
    """
    fields = tuple(fields)
    if not fields or len(fields)%2 == 0 or any(d not in range(5) for d in fields):
        raise ValueError("supply 2j-1 field magnitudes in the local path order")
    size = 1 << len(fields)
    costs = []
    weights = []
    for word in range(size):
        previous = cost = 0
        for i in range((len(fields)+1)//2):
            leaf = word >> (2*i) & 1
            shared = word >> (2*i-1) & 1 if i else 0
            previous = int(not leaf and not (shared and previous))
            cost += 1-previous
        costs.append(cost)
        weights.append(1 << (256*sum(d for i,d in enumerate(fields) if word >> i & 1)))
    kernel = costs[:]
    half = 1
    while half < size:
        for start in range(0,size,2*half):
            for i in range(start,start+half):
                a,b = kernel[i],kernel[i+half]
                kernel[i],kernel[i+half] = a+b,a-b
        half *= 2
    return weights,costs,kernel
