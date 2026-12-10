"""A length-only Hall square template with one positive input cell per ordinary graph edge."""

from collections import defaultdict
from itertools import combinations, pairwise

from blind_hall_coverage_on_a_fixed_square_support import edge, named_word


class CliqueCoverage:
    def __init__(self, vertices, target=None, *, side=None):
        self.vertices = vertices
        self.target = (vertices+1)//2 if target is None else target
        if vertices < 1 or not 0 <= self.target <= vertices:
            raise ValueError("expected a nonempty vertex set and a valid clique size")
        self.equations = []
        self.actions = []
        self.names = 2  # names 0 and 1 denote the pinned Booleans
        self.chosen = []
        opposite = []
        for _ in range(vertices):
            active, inactive = self.fresh(), self.fresh()
            self.chosen.append(active)
            opposite.append(inactive)
            self.equations.append((active,inactive,1,0))

        column = self.chosen.copy()
        digits = []
        self.full_adders = self.half_adders = 0
        while column:
            carries = []
            while len(column) >= 3:
                a,b,c = column.pop(),column.pop(),column.pop()
                tmp,ab = self.half(a,b)
                out,tc = self.half(tmp,c)
                carry = self.fresh()
                self.equations.append((ab,tc,carry,0))
                self.actions.append(("carry",ab,tc,carry))
                column.append(out)
                carries.append(carry)
                self.full_adders += 1
            if len(column) == 2:
                out,carry = self.half(*column)
                carries.append(carry)
                self.half_adders += 1
            else:
                out, = column
            digits.append(out)
            column = carries
        self.digits = tuple(digits)
        for j, out in enumerate(digits):
            self.equations.append((out,0,(self.target >> j) & 1,0))

        minimum = 4*len(self.equations)+1
        self.n = minimum if side is None else side
        if self.n < minimum or self.n % 8 != 1:
            raise ValueError("expected a sufficiently large side of the four-square template")
        self.equations.extend([(0,0,0,0)]*((self.n-minimum)//4))
        slots = defaultdict(list)
        for i, group in enumerate(self.equations):
            for port, label in enumerate(group):
                slots[label].append(4*i+port)
        self.chosen_slots = [slots[label][0] for label in self.chosen]
        self.edge_names = tuple(combinations(range(vertices),2))
        self.input_cells = tuple((self.chosen_slots[i],slots[opposite[j]][0])
                                 for i,j in self.edge_names)
        v = self.n-1
        fixed = bytearray((self.n*self.n+7)//8)
        def mark(i,j):
            pos = self.n*i+j
            fixed[pos//8] |= 1 << (pos%8)
        for i in range(v):
            mark(i,i)
        for i in slots[1]:
            mark(v,i)
        for i in slots[0]:
            mark(i,v)
        for label,occ in slots.items():
            if label > 1:
                for i,j in pairwise(occ + occ[:1]):
                    mark(i,j)
        self.fixed_missing = int.from_bytes(fixed,"little")
        self.easy = named_word(self.n,slots[1])

    def fresh(self):
        label = self.names
        self.names += 1
        return label

    def half(self, a, b):
        low, high, parity = self.fresh(), self.fresh(), self.fresh()
        self.equations.extend(((a,b,low,high),(parity,low,high,0)))
        self.actions.append(("half",a,b,low,high,parity))
        return parity,low

    def permission_projection(self):
        """Return constants and source bit labels; a positive source label is its one-based index."""
        # Use strings for the two constants so neither can be confused with a source input.
        n = self.n
        fixed = self.fixed_missing.to_bytes((n*n+7)//8,"little")
        labels = ["0" if fixed[i//8] >> (i%8) & 1 else "1" for i in range(n*n)]
        for k,(i,j) in enumerate(self.input_cells,1):
            if labels[n*i+j] != "1":
                raise ValueError("overlapping projection cells")
            labels[n*i+j] = k
        return labels

    def missing(self, graph):
        """Row-major complement of the projected permissions, for independent rank checks."""
        result = bytearray(self.fixed_missing.to_bytes((self.n*self.n+7)//8,"little"))
        source = graph.to_bytes((len(self.input_cells)+7)//8,"little")
        for k,(i,j) in enumerate(self.input_cells):
            if not source[k//8] >> (k%8) & 1:
                pos = self.n*i+j
                result[pos//8] |= 1 << (pos%8)
        return int.from_bytes(result,"little")

    def lift_subset(self, selected):
        """Build the canonical guess and Hall word for a subset of the requested cardinality."""
        if selected < 0 or selected >> self.vertices or selected.bit_count() != self.target:
            raise ValueError("expected a subset of the requested cardinality")
        values = [0]*self.names
        values[1] = 1
        for i,label in enumerate(self.chosen):
            values[label] = selected >> i & 1
            values[self.equations[i][1]] = 1-values[label]
        for kind,*op in self.actions:
            if kind == "half":
                a,b,low,high,parity = op
                values[low] = values[a] & values[b]
                values[high] = values[a] | values[b]
                values[parity] = values[a] ^ values[b]
            else:
                a,b,out = op
                values[out] = values[a]+values[b]
                assert values[out] <= 1
        assert sum(values[d]<<j for j,d in enumerate(self.digits)) == self.target
        true_slots = []
        guess = 0
        for index, names in enumerate(self.equations):
            a,b,c,d = (values[name] for name in names)
            assert a+b == c+d
            p = 4*index
            true_slots.extend(p+k for k,bit in enumerate((a,b,c,d)) if bit)
            cols = (p+2,p+3) if a == c else (p+3,p+2)
            for row,col in zip((p,p+1),cols,strict=True):
                guess |= edge(self.n,row,col) | edge(self.n,col,row)
        return guess, named_word(self.n,true_slots)

    def read_subset(self, word):
        return sum(((word >> slot) & 1) << i for i,slot in enumerate(self.chosen_slots))

    def read_guess(self, guess):
        # The first forward square pairs the vertex and its complement to the known 1 and 0.
        return sum(bool(guess & edge(self.n,4*i,4*i+2)) << i for i in range(self.vertices))
