"""Proper 3-CNF gates with a single varying literal sign for every supplied input bit."""


def zero_pad_rows(zeros):
    """Fix three distinct Boolean variables to zero by seven proper ternary clauses."""
    return [tuple(-v if mask >> i & 1 else v for i, v in enumerate(zeros))
            for mask in range(1, 8)]


class PinnedGateCNF:
    def __init__(self, width, word, *, pin_inputs=True):
        if type(width) is not int or width < 1 or type(word) is not int or not 0 <= word < 1 << width:
            raise ValueError("expected a positive width and a packed input word of that width")
        self.values = [0, *((word >> i) & 1 for i in range(width)), 0, 0, 0]
        zeros = tuple(range(width+1, width+4))
        self.pad, self.second, _ = zeros
        self.rows = zero_pad_rows(zeros)
        if pin_inputs:
            for v in range(1, width+1):
                self.rows.append((v if self.values[v] else -v, self.pad, self.second))

    def _forbid(self, names, mask):
        self.rows.append(tuple(-v if mask >> i & 1 else v for i, v in enumerate(names)))

    def xor(self, a, b):
        if a == b:
            return self.pad
        output = len(self.values)
        self.values.append(self.values[a] ^ self.values[b])
        for mask in (1, 2, 4, 7):
            self._forbid((a, b, output), mask)
        return output

    def conjunction(self, a, b):
        if a == b:
            return a
        if a == self.pad or b == self.pad:
            return self.pad
        output = len(self.values)
        self.values.append(self.values[a] & self.values[b])
        self.rows.extend(((-a, -b, output), (a, -output, self.pad), (b, -output, self.pad)))
        return output

    def parity(self, terms):
        terms = list(terms)
        if not terms:
            return self.pad
        while len(terms) > 1:
            joined = [self.xor(terms[i], terms[i+1]) for i in range(0, len(terms)-1, 2)]
            if len(terms) % 2:
                joined.append(terms[-1])
            terms = joined
        return terms[0]

    def require_true(self, v):
        if v in (self.pad, self.second):
            self.rows.append((self.pad, self.second, self.second+1))
        else:
            self.rows.append((v, self.pad, self.second))

    def require_equal(self, a, b):
        if a == b:
            return
        # Use a zero pad distinct from both argument wires.
        pad = next(v for v in (self.pad, self.second, self.second+1) if v not in (a, b))
        self.rows.extend(((-a, b, pad), (a, -b, pad)))

    def finish(self):
        extension = sum(bit << i for i, bit in enumerate(self.values[1:]))
        return tuple(self.rows), extension
