"""A bounded-degree three-dimensional matching family with prescribed parent arity."""

from fractions import Fraction
from itertools import accumulate

from alternating_cycles_on_diamond_matching_guides import named_exact_one_groups
from completing_balanced_physical_witnesses import BalancedMaxima, balanced_full_sampler, balanced_orientation_sampler
from retained_witnesses_for_exact_balanced_completion import GuideOrientationLaw


def transversal_pairs(r):
    """Their equality differences give all rectangles anchored at (0,0)."""
    result = set()
    for i in range(1, r):
        for j in range(1, r):
            remaining = iter(x for x in range(r) if x not in (0, j))
            perm = [0 if u == 0 else j if u == i else next(remaining) for u in range(r)]
            result.add(tuple(perm))
            perm[0], perm[i] = perm[i], perm[0]
            result.add(tuple(perm))
    return tuple(sorted(result))


def grid_checks(r, spread, copies):
    permutations = transversal_pairs(r)
    orders = [tuple(range(r))]
    if spread:
        permutations = sorted({tuple((j+shift) % r for j in p) for p in permutations for shift in range(r)})
        orders = []
        for mask in range(1 << (r-1).bit_length()):
            zero = [i for i in range(r) if not (mask & i).bit_count() % 2]
            one = [i for i in range(r) if (mask & i).bit_count() % 2]
            orders.extend((tuple(zero+one), tuple(zero[::-1]+one[::-1])))
    return [tuple(r*i+p[i] for i in order)
            for _ in range(copies) for p in permutations for order in orders]


class TripleCoverSource:
    """Reduce a positive exactly-one system of width 2 or 3 to a named three-partite matching."""

    def __init__(self, variables, groups):
        self.groups = tuple(tuple(group) for group in groups)
        self.offsets = tuple(accumulate((len(g) for g in self.groups), initial=0))
        self.part_size = self.offsets[-1]
        occurrences = [[] for _ in range(variables)]
        for base, group in zip(self.offsets, self.groups):
            if len(group) not in (2, 3) or len(set(group)) != len(group):
                raise ValueError("expected distinct variables at each binary or ternary exactly-one check")
            for j, var in enumerate(group):
                occurrences[var].append(base+j)
        successor = [0]*self.part_size
        for slots in occurrences:
            if not slots:
                raise ValueError("every logical variable needs an occurrence")
            for i, v in enumerate(slots):
                successor[v] = slots[(i+1) % len(slots)]
        self.triples = []
        self.options = []
        for base, group in zip(self.offsets, self.groups):
            for j in range(len(group)):
                slot = base+j
                active = len(self.triples)
                self.triples.append((slot, slot, base))
                left = right = None
                if j > 0:
                    left = len(self.triples)
                    self.triples.append((successor[slot], slot, base+j))
                if j+1 < len(group):
                    right = len(self.triples)
                    self.triples.append((successor[slot], slot, base+j+1))
                self.options.append((active, left, right))
        self.incident = [[] for _ in range(3*self.part_size)]
        for i, triple in enumerate(self.triples, 1):
            for layer, v in enumerate(triple):
                self.incident[layer*self.part_size+v].append(i)
        self.names, self.clauses, flags = named_exact_one_groups(len(self.triples), self.incident)
        if flags:
            raise ValueError("the three-dimensional matching must have maximum degree three")

    def encode(self, values):
        selected = bytearray((len(self.triples)+7)//8)
        for base, group in zip(self.offsets, self.groups):
            active = [j for j, v in enumerate(group) if values[v]]
            if len(active) != 1:
                raise ValueError("expected exactly one true variable at every check")
            choice = active[0]
            for j in range(len(group)):
                on, left, right = self.options[base+j]
                edge = on if j == choice else left if j > choice else right
                selected[edge//8] |= 1 << (edge % 8)
        return int.from_bytes(selected, 'little')

    def is_witness(self, raw):
        if raw < 0 or raw.bit_length() > len(self.triples):
            return False
        bits = raw.to_bytes((len(self.triples)+7)//8, 'little')
        return all(sum(bits[(i-1)//8] >> ((i-1) % 8) & 1 for i in group) == 1 for group in self.incident)


def supported(word, parents):
    union = 0
    for p in parents:
        union |= p
    return word & ~union == 0


class RowColumnCovers:
    def __init__(self, r, marks, *, spread=True, copies=None):
        if r < 3 or marks < 1:
            raise ValueError("expected at least three rows and a positive number of binary marks")
        copies = marks if copies is None else copies
        if copies < 1:
            raise ValueError("expected at least one copy of each grid check")
        self.r, self.marks, self.bank_size = r, marks, 1 << marks
        self.checks = grid_checks(r, spread, copies)
        self.count = self.bank_size**r+r*self.bank_size+r-1
        self.first_column = r*self.bank_size
        self.prefix_start = r*r+r*(1+2*marks)
        next_var = self.prefix_start
        groups = []
        for scope in self.checks:
            s = [next_var+2*j for j in range(r-1)]
            next_var += 2*(r-1)
            groups.extend((v, v+1) for v in s)
            groups.append((scope[0], s[0]+1))
            groups.extend((s[j-1], scope[j], s[j]+1) for j in range(1, r-1))
            groups.append((s[-1], scope[-1]))
        for i in range(r):
            inactive = r*r+i*(1+2*marks)
            groups.append((r*i+r-1, inactive))
            groups.extend((inactive, inactive+1+2*j, inactive+2+2*j) for j in range(marks))
        self.variables = next_var
        self.source = TripleCoverSource(next_var, groups)

    def address(self, index):
        if not 0 <= index < self.count:
            raise ValueError("matching index outside its exact range")
        if index < self.first_column:
            i, bits = divmod(index, self.bank_size)
            return "row", i, bits
        offset = index-self.first_column
        if offset < self.r-1:
            return "column", offset, 0
        return "column", self.r-1, offset-(self.r-1)

    def unrank(self, index):
        kind, line, bits = self.address(index)
        r = self.r
        values = bytearray(self.variables)
        for i in range(r):
            for j in range(r):
                values[r*i+j] = (i == line) if kind == "row" else (j == line)
            inactive = r*r+i*(1+2*self.marks)
            values[inactive] = 1-values[r*i+r-1]
            if not values[inactive]:
                choices = bits if kind == "row" else bits >> (i*self.marks)
                for j in range(self.marks):
                    values[inactive+1+2*j+((choices >> j) & 1)] = 1
        first = self.prefix_start
        for scope in self.checks:
            active = next(j for j, v in enumerate(scope) if values[v])
            for j in range(r-1):
                values[first+2*j] = j >= active
                values[first+2*j+1] = j < active
            first += 2*(r-1)
        return self.source.encode(values)

    def bank(self):
        return tuple(self.unrank(i*self.bank_size+choice) for i in range(self.r)
                     for choice in (0, self.bank_size-1))

    def from_bank(self, index, bank=None):
        kind, line, choices = self.address(index)
        bank = self.bank() if bank is None else bank
        word = self.unrank(index)
        if kind == "row":
            if not supported(word, bank[2*line:2*line+2]):
                raise ValueError("requested row exceeds its two legal parents")
        else:
            parents = []
            for i in range(self.r):
                flags = (choices >> (i*self.marks)) % self.bank_size
                parents.append(self.from_bank(i*self.bank_size+flags, bank))
            if not supported(word, parents):
                raise ValueError("requested column exceeds its selected row parents")
        return word

    def uniform(self, rng):
        return self.from_bank(rng.randrange(self.count))

    def full_sampler(self, retained):
        src = self.source
        return balanced_full_sampler(src.names, src.clauses, retained, self.uniform)


class SuppressedColumnGuide:
    def __init__(self, covers):
        self.covers = covers
        self.star = covers.unrank(covers.first_column)
        self.rare = Fraction(covers.r*covers.marks, covers.count**2)
        self.other = (1-self.rare)/(covers.count-1)

    def draw(self, rng):
        if rng.randrange(self.rare.denominator) < self.rare.numerator:
            return self.star
        index = rng.randrange(self.covers.count-1)
        return self.covers.unrank(index+int(index >= self.covers.first_column))

    def score(self, raw):
        if not self.covers.source.is_witness(raw):
            return Fraction(0)
        return self.rare if raw == self.star else self.other

    def uniform_by_thinning(self, rng):
        accept = self.rare/self.other
        while True:
            word = self.draw(rng)
            if word == self.star or rng.randrange(accept.denominator) < accept.numerator:
                return word

    def physical_proposal(self, retained):
        src = self.covers.source
        maxima = BalancedMaxima(src.names, src.clauses)
        return balanced_orientation_sampler(maxima, retained, GuideOrientationLaw(maxima, self))
