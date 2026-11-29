"""Two input-only decisions and their unique-witness signed 3-CNF restrictions."""

from equality_sign_queries import rank
from sampler_cut_mixtures import mgg_edges


class PairedDecision:
    """A bipartite core with a leaf per site, named by x then y coordinates."""

    def __init__(self, n, layers):
        if type(n) is not int or n < 1:
            raise ValueError("expected a positive integer number of pairs")
        self.n = n
        self.low = (1 << self.n)-1
        self.all = (1 << (2*self.n))-1
        self.layers = tuple(tuple(layer) for layer in layers)
        self.columns = [1 << i for i in range(self.n)]*2
        self.phase_edges = [(i, self.n+i) for i in range(self.n)]
        controls, targets, edges = set(), set(), set()
        for layer in self.layers:
            if len({wire for gate in layer for wire in gate}) != 2*len(layer):
                raise ValueError("each layer must be a matching")
            for v, target in layer:
                u = target-self.n
                if not (0 <= u < n and 0 <= v < n) or (u, v) in edges:
                    raise ValueError("each core edge must be simple and inside the two registers")
                controls.add(v)
                targets.add(u)
                edges.add((u, v))
                self.columns[v] |= 1 << u
                self.phase_edges.append((u, v))
        if controls & targets:
            raise ValueError("the core edge orientation must come from a bipartition")

    def shear(self, word):
        if type(word) is not int or not 0 <= word <= self.all:
            raise ValueError("word lies outside the grid registers")
        for layer in self.layers:
            for control, target in layer:
                word ^= ((word >> control) & 1) << target
        return word

    def accepts(self, word, phase=False):
        decoded = self.shear(word)
        x, y = decoded & self.low, decoded >> self.n
        return (x & y).bit_count() % 2 == 1 if phase else x == y

    def affine_cut_dimension(self, mask):
        if type(mask) is not int or not 0 <= mask <= self.all:
            raise ValueError("cut lies outside the grid registers")
        groups = ([], [])
        for i, column in enumerate(self.columns):
            groups[mask >> i & 1].append(column)
        return sum(rank(group) for group in groups)-self.n

    def signed_instance(self, word, phase=False):
        """Return the proper 3-CNF and the deterministic extension of all pinned inputs."""
        if type(word) is not int or not 0 <= word <= self.all:
            raise ValueError("word lies outside the grid registers")
        values = [0, *((word >> i) & 1 for i in range(2*self.n)), 0, 0, 0]
        zeros = tuple(range(2*self.n+1, 2*self.n+4))
        pad, second, _ = zeros
        rows = []

        def forbid(names, mask):
            rows.append(tuple(-v if mask >> i & 1 else v for i, v in enumerate(names)))

        def fresh(bit):
            values.append(bit)
            return len(values)-1

        def xor(a, b):
            output = fresh(values[a] ^ values[b])
            for mask in (1, 2, 4, 7):
                forbid((a, b, output), mask)
            return output

        for mask in range(1, 8):
            forbid(zeros, mask)
        for v in range(1, 2*self.n+1):
            rows.append((v if values[v] else -v, pad, second))
        outputs = list(range(self.n+1, 2*self.n+1))
        for layer in self.layers:
            for control, target in layer:
                i = target-self.n
                outputs[i] = xor(outputs[i], control+1)
        if phase:
            terms = []
            for x, y in enumerate(outputs, start=1):
                output = fresh(values[x] & values[y])
                rows.extend(((-x, -y, output), (x, -output, pad), (y, -output, pad)))
                terms.append(output)
            while len(terms) > 1:
                joined = [xor(terms[i], terms[i+1]) for i in range(0, len(terms)-1, 2)]
                if len(terms) % 2:
                    joined.append(terms[-1])
                terms = joined
            rows.append((terms[0], pad, second))
        else:
            for x, y in enumerate(outputs, start=1):
                rows.extend(((-x, y, pad), (x, -y, pad)))
        extension = sum(bit << (v-1) for v, bit in enumerate(values[1:], start=1))
        return tuple(rows), extension


class GridDecision(PairedDecision):
    """Open square grid with four directional CNOT layers."""

    def __init__(self, side):
        if type(side) is not int or side < 1:
            raise ValueError("expected a positive integer side length")
        self.side = side
        n = side**2
        layers = []
        for dy, dx in ((0, 1), (0, -1), (1, 0), (-1, 0)):
            gates = []
            for u in range(n):
                y, x = divmod(u, side)
                v_y, v_x = y+dy, x+dx
                if (x+y) % 2 == 0 and 0 <= v_x < side and 0 <= v_y < side:
                    gates.append((v_y*side+v_x, n+u))
            layers.append(gates)
        super().__init__(n, layers)


def expander_decision(side):
    """Simple bipartite double of the degree-eight Margulis graph plus its identity matching."""
    if type(side) is not int or side < 1:
        raise ValueError("expected a positive integer side length")
    half, n = side**2, 2*side**2
    edges = {(i, i) for i in range(half)}
    for u, v in mgg_edges(side):
        edges.update(((u, v), (v, u)))
    layers, used = [], [set() for _ in range(n)]
    for u, v in sorted(edges):
        right = half+v
        color = 0
        while color in used[u] or color in used[right]:
            color += 1
        if color == len(layers):
            layers.append([])
        used[u].add(color)
        used[right].add(color)
        layers[color].append((right, n+u))
    return PairedDecision(n, layers)
