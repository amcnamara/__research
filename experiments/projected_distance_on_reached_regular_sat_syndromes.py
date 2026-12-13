"""Build nine linked blocks of ordinary SAT labels and count exact field roots.

All variables and clauses keep both or all seven local records, respectively.
Coefficient positions follow one copy at a time. Within each copy use the
ordered variables first, then the ordered clauses with lexicographic records.
"""

from normalized_cubic_slices_on_a_signed_three_sat_input import Program, holds
from check_protected_offsets_by_full_binary_prism_tensors import residue

SQUARE = tuple(sum(((v >> j) & 1) << (2*j) for j in range(8)).to_bytes(2, "little")
               for v in range(256))


def roots(p, q):
    """Degree of gcd(p,X^q-X) over GF(2), using byte-at-a-time reductions."""
    if p <= 0 or q < 2 or q & (q-1):
        raise ValueError("nonzero polynomial and power-of-two field required")
    d = p.bit_length()-1
    mult = [(i << d) ^ residue(i << d, p) for i in range(256)]
    x = 2
    for _ in range(q.bit_length()-1):
        data = x.to_bytes((x.bit_length()+7)//8, "little")
        x = int.from_bytes(b"".join(SQUARE[c] for c in data), "little")
        while x.bit_length() > d:
            shift = max(0, x.bit_length()-d-8)
            x ^= mult[x >> (shift+d)] << shift
    x ^= 2
    while x:
        p, x = x, residue(p, x)
    return p.bit_length()-1


def pack(indices, length):
    raw = bytearray((length+7)//8)
    for j in indices:
        raw[j//8] |= 1 << (j%8)
    return int.from_bytes(raw, "little")


def sizing(initial):
    """The twelve-bit jumps are fixed independently of all truth values."""
    q = 4096**2
    while (q-1)//585 < 10*(initial+180):
        q *= 4096
    r = (q-1)//585
    assert 585*r+1 == q and (q-1) % (9*r) == 0
    assert 64*9*r <= q < 256*9*r
    return q, r, r//20


class NineCopies:
    def __init__(self, eta, size, clauses):
        p = Program(eta)
        self.p = p
        self.rows = list(p.rows)
        self.n = p.n
        self.clauses = tuple(clauses)
        self.working = self.new()
        self.one = self.new()
        self.rows.append((self.one,3,4))
        self.data = [self.new() for _ in range(size)]
        x = self.working
        for a in self.data:
            self.rows.append((x,-a,3))
        self.gates = []
        for clause in self.clauses:
            if len(clause) != 3 or len(set(map(abs,clause))) != 3:
                raise ValueError("proper 3-CNF required")
            a, b, c = [self.data[abs(i)-1]*(1 if i>0 else -1) for i in clause]
            h = self.new()
            self.rows.extend(((x,h,3),(-a,h,3),(-x,a,-h),(h,b,c)))
            self.gates.append((h,a))

        self.links = {}
        for a in [x]+self.data:
            twin = self.new()
            self.links[a] = twin
            self.rows.extend(((-a,twin,3),(a,-twin,3)))
        self.initial = self.length
        self.q, self.r, self.count = sizing(self.initial)
        self.dummies = []
        for _ in range(self.count-1):
            a, b = self.new(), self.new()
            self.dummies.append((a,b))
            self.rows.extend(((-a,3,4),(b,3,4)))
        deficit = self.r-self.length
        for u in range(14):
            extra, rem = divmod(deficit-9*u, 7)
            if not rem and extra >= 0 and (self.block_count+extra) % 2:
                break
        else:
            raise AssertionError("padding")
        self.filler = [self.new() for _ in range(u)]
        self.rows.extend((-a,3,4) for a in self.filler)
        self.rows.extend([self.rows[0]]*extra)
        self.adjust = (u,extra)
        assert self.length == self.r and self.block_count % 2 == 1

    def new(self):
        self.n += 1
        return self.n

    @property
    def num_clauses(self):
        return len(self.rows)+2*len(self.links)

    @property
    def length(self):
        return 2*self.n+7*self.num_clauses

    @property
    def block_count(self):
        return self.n+self.num_clauses

    def places(self, slot, last):
        """The two moving variables are never read together in a clause."""
        if not 0 <= slot < self.count:
            raise ValueError("bad slot")
        movable = list(self.dummies)
        pair = (self.working, self.one)
        movable.insert(slot, pair[::-1] if last else pair)
        order = list(range(1, self.p.n+1))
        order.extend(v for ab in movable for v in ab)
        seen = set(order)
        order.extend(i for i in range(1, self.n+1) if i not in seen)
        assert len(order) == len(set(order)) == self.n
        return {old: i for i, old in enumerate(order, 1)}

    def name_maps(self, slot, swapped=True):
        reg, last = self.places(slot, False), self.places(slot, True)
        return [{i: j+self.n*t for i, j in (last if swapped and t == 8 else reg).items()}
                for t in range(9)]

    def raw(self, chart, t):
        """Print the ternary clauses at copy t, including its outbound pair."""
        names, other = chart[t], chart[(t+1)%9]
        for row in self.rows:
            yield tuple(names[abs(a)]*(1 if a > 0 else -1) for a in row)
        for a, b in self.links.items():
            yield -names[a], other[a], names[b]
            yield -names[a], other[a], -names[b]

    def extend(self, solution=None):
        """Default if None. Otherwise select the supplied original formula word."""
        alt = int(solution is not None)
        z = self.p.genuine(())
        z.update({self.working: alt, self.one: 1})
        z.update(zip(self.data, solution if alt else [0]*len(self.data), strict=True))
        for h, a in self.gates:
            z[h] = int(not alt or z[abs(a)] == int(a > 0))
        for a, b in self.links.items():
            z[b] = z[a]
        for a, b in self.dummies:
            z[a] = 0
            z[b] = 1
        z.update(dict.fromkeys(self.filler, 0))
        assert len(z) == self.n
        return z

    def selector(self, chart, word):
        """Produce a bit polynomial of the full named selection, or reject."""
        values = {names[i]: v for names in chart for i, v in word.items()}
        pieces = []
        for t, names in enumerate(chart):
            ids = [2*(i-t*self.n-1)+values[i] for i in names.values()]
            for j, row in enumerate(self.raw(chart, t)):
                if not holds(row, values):
                    return None
                pos = clause_position(row, values)
                ids.append(2*self.n+7*j+pos)
            assert len(ids) == self.block_count
            pieces.append(pack(ids, self.r))
        return sum(x << (t*self.r) for t, x in enumerate(pieces))

    def place(self):
        """Polynomial search, using only the public default."""
        chart = self.name_maps(0, swapped=False)
        baseline = self.selector(chart, self.extend())
        for j in range(self.count):
            p = baseline ^ (15 << (8*self.r+2*self.p.n+4*j))
            count = roots(p, self.q)
            if count <= self.r:
                return j, p, count
        raise AssertionError("no placement passed")


def clause_position(row, values):
    assert len(set(map(abs,row))) == 3
    actual = forbidden = 0
    for x in sorted(row, key=abs):
        actual = 2*actual+values[abs(x)]
        forbidden = 2*forbidden+int(x < 0)
    assert actual != forbidden
    return actual-int(actual > forbidden)
