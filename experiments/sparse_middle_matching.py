"""Count and sample flat words in three matchings with sparse unrestricted middle pairs."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import SystemRandom

from affine_physical_xor_path import disjoint_stage_sampler, local_interval
from implication_pair_selection import groups
from xor_output_parity_path import ParityStage, from_parity_clauses


def validate(layers):
    if len(layers) != 3:
        raise ValueError("expected three perfect matchings")
    width = 2*len(layers[0])
    if width < 4:
        raise ValueError("a simple cubic graph needs at least four vertices")
    neighbors = [[] for _ in range(width)]
    seen = set()
    for layer, masks in zip(layers, ({6}, {14, 15}, {14})):
        covered = set()
        for (v, w), mask in layer:
            edge = tuple(sorted((v, w)))
            if (v == w or v not in range(width) or w not in range(width) or mask not in masks
                    or v in covered or w in covered or edge in seen):
                raise ValueError("invalid matching edge, table or repeated pair")
            covered.update(edge)
            seen.add(edge)
            neighbors[v].append(w)
            neighbors[w].append(v)
        if len(covered) != width:
            raise ValueError("an input layer is not a perfect matching")
    queue, reached = [0], {0}
    for v in queue:
        for w in neighbors[v]:
            if w not in reached:
                queue.append(w)
                reached.add(w)
    if len(reached) != width:
        raise ValueError("the three matchings must be connected")
    return width


def support_bound(width, free_count):
    return sum(comb(free_count, d)*comb(width//2-d, d)
               for d in range(min(free_count, width//4)+1))


def defect_words(layers):
    """Propagate both first-bit choices for every admissible pair of 00 and 11 sets."""
    width = validate(layers)
    middle = layers[1]
    free = [i for i, (_, mask) in enumerate(middle) if mask == 15]
    neighbors = [[] for _ in range(width)]
    for k, layer in enumerate(layers):
        for i, ((v, w), _) in enumerate(layer):
            key = i if k == 1 else None
            neighbors[v].append((w, key))
            neighbors[w].append((v, key))
    for d in range(min(len(free), width//4)+1):
        for zeros in combinations(free, d):
            z = frozenset(zeros)
            for ones in combinations((i for i in range(len(middle)) if i not in z), d):
                defective = z.union(ones)
                bits, queue = {0: 0}, [0]
                consistent = True
                for v in queue:
                    for w, key in neighbors[v]:
                        value = bits[v] ^ (key not in defective)
                        if w in bits:
                            if bits[w] != value:
                                consistent = False
                                break
                        else:
                            bits[w] = value
                            queue.append(w)
                    if not consistent:
                        break
                if consistent:
                    for start in (0, 1):
                        if all((bits[middle[i][0][0]] ^ start) == int(i not in z) for i in defective):
                            yield tuple(bits[v] ^ start for v in range(width))


def cycle_literals(width, layers):
    adj = [[] for _ in range(width)]
    for layer in (layers[0], layers[2]):
        for (v, w), _ in layer:
            adj[v].append(w)
            adj[w].append(v)
    literals = [0]*width
    variables = 0
    for start, lit in enumerate(literals):
        if lit:
            continue
        variables += 1
        literals[start] = variables
        queue = [start]
        for v in queue:
            for w in adj[v]:
                if not literals[w]:
                    literals[w] = -literals[v]
                    queue.append(w)
                else:
                    assert literals[w] == -literals[v]
    return variables, literals


def symmetric_order(variables, rows):
    """Map each SCC and its complementary SCC to one signed index in elimination order."""
    component = groups(variables, rows)
    opposite = {label: component[-v] for v, label in component.items()}
    if any(c == other for c, other in opposite.items()):
        return None
    incoming = {c: set() for c in opposite}
    outgoing = {c: set() for c in opposite}
    for a, b in rows:
        for i, j in ((-a, b), (-b, a)):
            v, w = component[i], component[j]
            if v != w:
                incoming[w].add(v)
                outgoing[v].add(w)
    available = deque(c for c in opposite if not incoming[c])
    index = {}
    while available:
        v = available.popleft()
        if v in index:
            continue
        w = opposite[v]
        number = len(index)//2+1
        index[v], index[w] = number, -number
        for c in (v, w):
            for after in outgoing[c]:
                if after not in index:
                    incoming[after].remove(c)
                    if not incoming[after]:
                        available.append(after)
    assert len(index) == len(opposite)
    return {v: index[c] for v, c in component.items()}


class MiddleMatching:
    def __init__(self, layers):
        self.width = validate(layers)
        self.unrestricted = sum(mask == 15 for _, mask in layers[1])
        n, physical = cycle_literals(self.width, layers)
        clauses = [(physical[v], physical[w]) for (v, w), mask in layers[1] if mask == 14]
        index = symmetric_order(n, clauses)
        self.literals = None if index is None else tuple(index[v] for v in physical)
        self.steps = []
        self.boundary = 0
        if index is None:
            return
        pairs = {tuple(sorted((index[a], index[b]))) for a, b in clauses if index[a] != -index[b]}
        variables = max(map(abs, index.values()))
        tested = [[] for _ in range(variables+1)]
        last_use = list(range(variables+1))
        for a, b in sorted(pairs):
            last = max(abs(a), abs(b))
            tested[last].append((a, b))
            for lit in (a, b):
                last_use[abs(lit)] = max(last_use[abs(lit)], last)
        boundary = ()
        for j in range(1, variables+1):
            available = boundary+(j,)
            pos = {v: i for i, v in enumerate(available)}
            tests = tuple((pos[abs(a)], int(a < 0), pos[abs(b)], int(b < 0)) for a, b in tested[j])
            keep = tuple(pos[v] for v in available if last_use[v] > j)
            self.steps.append((len(boundary), tests, keep))
            boundary = tuple(available[i] for i in keep)
            self.boundary = max(self.boundary, len(boundary))
        assert not boundary and self.boundary <= 2*self.unrestricted

    def counter(self, pins=None):
        """Pins use physical vertex numbers. The return object also un-ranks all completions."""
        return MiddleCounter(self, {} if pins is None else pins)


class MiddleCounter:
    def __init__(self, model, pins):
        if any(v not in range(model.width) or b not in (0, 1) for v, b in pins.items()):
            raise ValueError("invalid parity pin")
        self.model, self.total = model, 0
        self.fixed = {}
        if model.literals is None:
            return
        for v, bit in pins.items():
            lit = model.literals[v]
            value = bit ^ int(lit < 0)
            if self.fixed.setdefault(abs(lit), value) != value:
                return
        self.tails = [{} for _ in model.steps]+[{(): 1}]
        for i in reversed(range(len(model.steps))):
            size = model.steps[i][0]
            for state in product((0, 1), repeat=size):
                self.tails[i][state] = sum(count for _, _, count in self.choices(i, state))
        self.total = self.tails[0][()]

    def choices(self, i, state):
        _, tests, keep = self.model.steps[i]
        options = (self.fixed[i+1],) if i+1 in self.fixed else (0, 1)
        for bit in options:
            values = state+(bit,)
            if all(values[a] != false_a or values[b] != false_b for a, false_a, b, false_b in tests):
                after = tuple(values[j] for j in keep)
                yield bit, after, self.tails[i+1][after]

    def unrank(self, rank):
        if rank not in range(self.total):
            raise ValueError("rank outside the feasible words")
        state, bits = (), [0]
        for i in range(len(self.model.steps)):
            for bit, after, count in self.choices(i, state):
                if rank < count:
                    state = after
                    bits.append(bit)
                    break
                rank -= count
        return tuple(bits[abs(lit)] ^ int(lit < 0) for lit in self.model.literals)

    def draw(self, rng=None):
        if not self.total:
            raise ValueError("empty evidence has no conditional law")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self.total))


def chain_layers(lengths, repeats=3):
    """Each row is a monotone implication chain beginning at the same root."""
    if not lengths or min(lengths) < 1 or repeats < 3:
        raise ValueError("expected positive chain lengths and at least three opposite pairs per cycle")
    first, middle, last = [], [], []
    roots = max(3, len(lengths))
    sizes = [roots]+[repeats]*sum(lengths)
    slots, start = [], 0
    for r in sizes:
        for j in range(r):
            first.append(((start+2*j, start+2*j+1), 6))
            last.append(((start+2*j+1, start+(2*j+2)%(2*r)), 14))
        slots.append([(start+2*j, start+(2*j+3)%(2*r)) for j in range(r)])
        start += 2*r
    row = 1
    for i, length in enumerate(lengths):
        visits = [slots[0][i]]+[slots[v][0] for v in range(row, row+length)]
        for j, (_, negative) in enumerate(visits):
            positive = visits[(j+1) % len(visits)][0]
            middle.append(((negative, positive), 15 if j == length else 14))
        row += length
    for v, options in enumerate(slots):
        used = len(lengths) if v == 0 else 1
        middle.extend((pair, 14) for pair in options[used:])
    return first, middle, last


class PhysicalMiddle:
    """Draw the full physical law by listing the complete compatible syndromes."""
    def __init__(self, path, layers):
        self.path = path
        self.model = MiddleMatching(layers)
        st = path.stage
        self.edges = tuple(st.scopes[:len(st.edge_groups)])
        if len(self.edges) != self.model.width:
            raise ValueError("matching width differs from the physical path")
        self.copies = len(st.edge_groups[0])
        self.pins = {i: st.syndromes[e] for i, e in enumerate(self.edges) if e in st.syndromes}

    def stages(self):
        counter = self.model.counter(self.pins)
        for rank in range(counter.total):
            word = counter.unrank(rank)
            yield ParityStage(self.path.stage.source, dict(zip(self.edges, word)), self.copies)

    def count_interval(self, epsilon):
        epsilon = Fraction(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        lo = hi = 0
        for stage in self.stages():
            left, right = local_interval(stage, epsilon)
            lo += left
            hi += right
        return lo, hi

    def prepare_uniform_proposal(self):
        """Draw the exact uniform syndrome, then complete all physical coordinates conditionally."""
        counter = self.model.counter(self.pins)
        if not counter.total:
            raise ValueError("empty evidence has no conditional law")
        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            word = counter.draw(rng)
            stage = ParityStage(self.path.stage.source, dict(zip(self.edges, word)), self.copies)
            return self.path.body.named_draw(*stage.prepare_full_sampler()(rng))
        return draw

    def prepare_sampler(self):
        stages = list(self.stages())
        if not stages:
            raise ValueError("empty evidence has no conditional law")
        draw = disjoint_stage_sampler(self.path.body, stages)
        return lambda rng=None: draw(SystemRandom() if rng is None else rng)


def from_sparse_middle_clauses(clauses, spacer, demand_after, layers, parent_pins=None,
                               parity_pins=None, demand_step=None):
    """Every matching vertex is named by its two printed parent variable IDs."""
    path = from_parity_clauses(clauses, spacer, demand_after, parity_pins or {}, parent_pins, demand_step)
    st, body = path.stage, path.body
    index = {frozenset(body.parent_ids[v] for v in st.scopes[i]): i for i in range(len(st.edge_groups))}
    numbered = [[((index[frozenset(v)], index[frozenset(w)]), mask) for (v, w), mask in layer]
                for layer in layers]
    return PhysicalMiddle(path, numbered)
