"""Print binary XOR gates, including all mask preparation and output reconstruction gates."""

from itertools import combinations


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def xor_terms(terms):
    result = 0
    for term in terms:
        result ^= term
    return result


def row_basis(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()-1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return basis


def belongs(mask, basis):
    while mask:
        row = basis.get(mask.bit_length()-1)
        if row is None:
            return False
        mask ^= row
    return True


class Listing:
    def __init__(self, n, seeds):
        self.n = n
        self.inputs = n+seeds
        self.parents = []
        self.labels = [1 << i for i in range(self.inputs)]
        self.local = [1 << i for i in range(n)] + [0]*seeds
        self.kind = ["site"]*n + ["seed"]*seeds
        self.zero = self.emit((), "zero")

    def emit(self, parents, kind, local=0):
        parents = tuple(parents)
        assert len(parents) <= 2
        self.parents.append(parents)
        self.labels.append(xor_terms(self.labels[i] for i in parents))
        self.kind.append(kind)
        self.local.append(local)
        return len(self.labels)-1

    def evaluate(self, values):
        assert len(values) == self.inputs
        wires = list(values)
        for parents in self.parents:
            wires.append(xor_terms(wires[v] for v in parents))
        return wires

    def definitions(self):
        for i, parents in enumerate(self.parents, self.inputs):
            for pattern in range(1 << len(parents)):
                signs = [-(v+1) if pattern >> j & 1 else v+1 for j, v in enumerate(parents)]
                yield (*signs, (i+1) if pattern.bit_count() & 1 else -(i+1))


def base_program(n, sketch):
    """A shared prefix DAG independent of the masking matrix."""
    gates, cache = [], {}
    def combine(a, b):
        key = (a, b)
        if key not in cache:
            cache[key] = n+len(gates)
            gates.append(key)
        return cache[key]

    outputs = []
    for row in sketch:
        sites = list(bits(row))
        node = sites[0]
        for j in sites[1:]:
            node = combine(node, j)
        outputs.append(node)
    return gates, outputs


def masked_program(n, sketch, layers, independent=False):
    """One scalar seed per public matrix row, or an independent n-bit seed vector per layer."""
    levels = len(layers)
    listing = Listing(n, n*levels if independent else levels)

    def seed_signal(level, mask):
        if independent:
            sites = list(bits(mask))
            if not sites:
                return listing.zero
            node = n*(level+1)+sites[0]
            for j in sites[1:]:
                node = listing.emit((node, n*(level+1)+j), "one seed layer")
            return node
        return n+level if (mask & layers[level]).bit_count() & 1 else listing.zero

    masked = []
    for site in range(n):
        node = site
        for level in range(levels):
            node = listing.emit((node, seed_signal(level, 1 << site)), "input prefix", 1 << site)
        masked.append(node)
    gates, outputs = base_program(n, sketch)
    for a, b in gates:
        masked.append(listing.emit((masked[a], masked[b]), "shared computation"))
    decoded = []
    for row, output in zip(sketch, outputs):
        node = masked[output]
        for level in range(levels):
            node = listing.emit((node, seed_signal(level, row)), "output prefix")
        assert listing.labels[node] == row
        decoded.append(node)
    return listing, decoded


def inspect_small_subsets(listing, sketch, cap, visit=None):
    """Test the stronger locality inclusion, accounting for which old sites were touched."""
    raw_only = (1 << listing.n)-1
    bases = {}
    total = surviving = 0
    for depth in range(1, cap+1):
        for subset in combinations(range(len(listing.labels)), depth):
            total += 1
            label = xor_terms(listing.labels[j] for j in subset)
            if label & ~raw_only:
                continue
            surviving += 1
            sites = 0
            for j in subset:
                sites |= listing.local[j]
            if sites not in bases:
                bases[sites] = row_basis([*sketch, *(1 << i for i in bits(sites))])
            if not belongs(label, bases[sites]):
                return total, surviving, (subset, label, sites)
            if visit:
                visit(subset, label, sites)
    return total, surviving, None


def bridge_source(core, count):
    """Attach seed and guard variables as genuine positions in connected proper ternaries."""
    n = max(abs(v) for row in core for v in row)
    last = 1
    tails, seeds, guards = [], [], []
    for j in range(count):
        seed, guard = n+2*j+1, n+2*j+2
        tails.append((last, seed, guard))
        seeds.append(seed)
        guards.append(guard)
        last = guard
    return [*core, *tails], seeds, guards
