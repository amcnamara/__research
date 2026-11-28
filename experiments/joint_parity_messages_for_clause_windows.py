"""Joint cold contractions on shared planar edge blocks and ordered private windows."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, lcm, prod
from random import SystemRandom

import networkx as nx

from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from finite_windows_for_cold_clauses import cut_helper_factor, native_tables, split_cycle
from passive_packet_perfect_sample import coin
from planar_cold_clause_partition import COLD, planar_augmentation


ONES = (1, 1)
PIN = ((1, 0), (0, 1))


def integer_weights(values):
    values = tuple(map(F, values))
    denominator = lcm(*(v.denominator for v in values))
    numbers = tuple(int(denominator*v) for v in values)
    divisor = reduce(gcd, numbers) or 1
    return tuple(n//divisor for n in numbers), F(divisor, denominator)


class CoreBlock:
    def __init__(self, edges, weights):
        self.edges = tuple(edges)
        self.weights = {e: weights[e] for e in edges}
        self.marks = {}
        degrees = Counter(x for e in edges for x in e)
        self.cycle = len(edges) > 2 and all(d == 2 for d in degrees.values())
        if len(edges) > 1 and not self.cycle:
            self.augmented, self.joins, _ = planar_augmentation(self.weights)

    def mass(self, messages, pins):
        fields = dict(self.weights)
        for i, pair in messages.items():
            e = self.marks[i]
            a, b = fields[e]
            fields[e] = a*pair[0], b*pair[1]
        for e in self.edges:
            if e in pins:
                a, b = fields[e]
                fields[e] = (a, 0) if pins[e] == 0 else (0, b)
        if len(fields) == 1:
            return sum(next(iter(fields.values())))
        if self.cycle:
            # Projection onto an even number of differences on this cycle.
            doubled = prod(a+b for a, b in fields.values()) + prod(a-b for a, b in fields.values())
            return doubled // 2 if isinstance(doubled, int) else doubled / 2
        mass = self.joins.mass([fields.get(e, ONES) for e in self.augmented])
        return mass.numerator if mass.denominator == 1 else mass


class BlockWindowLaw:
    def __init__(self, law):
        self.law = law
        core = law.core
        if core.omitted_bound:
            raise ValueError("the joint calculation requires the complete retained core")
        graph = nx.Graph()
        root = F(1, 1 << 32)
        self.scalar = root ** core.constant
        weights = {}
        for scope, coefficient in core.terms.items():
            edge = (0, scope[0]) if len(scope) == 1 else scope
            pair, factor = integer_weights((root ** coefficient, root ** -coefficient))
            weights[edge] = pair
            self.scalar *= factor
            graph.add_edge(*edge)
        self.graph = graph
        self.free = tuple(v for v in core.variables if v not in graph and v not in core.fixed)
        self.scalar *= 1 << (len(self.free) + nx.number_connected_components(graph) - int(0 in graph))
        edge_blocks = sorted(tuple(sorted(tuple(sorted(e)) for e in block))
                             for block in nx.biconnected_component_edges(graph))
        self.blocks = [CoreBlock(edges, weights) for edges in edge_blocks]
        self.edge_block = {e: j for j, block in enumerate(self.blocks) for e in block.edges}
        self.owners = []
        self.tables = []
        self.scales = []
        for i, (f, matrices) in enumerate(zip(law.transfers, native_tables(law))):
            edge = tuple(sorted(f.packet.edge))
            owner = self.edge_block[edge]
            self.blocks[owner].marks[i] = edge
            self.owners.append(owner)
            values, factor = integer_weights((*matrices[0], *matrices[1]))
            self.tables.append((values[:4], values[4:]))
            self.scales.append(factor)

    def pins(self, pins):
        result = {}
        for e, b in (pins or {}).items():
            edge = tuple(sorted(e))
            if edge not in self.edge_block or b not in BITS or result.get(edge, b) != b:
                raise ValueError("use consistent original retained-edge difference pins")
            result[edge] = b
        return result

    def window_network(self, stride=22, *, absorb=False):
        return WindowNetwork(self, stride, absorb)

    def block_order(self, roots=None):
        """Accept one distinct retained edge naming each successive block, or block indices."""
        if roots is None:
            return list(dict.fromkeys([*self.owners, *range(len(self.blocks))]))
        result = [self.edge_block[tuple(sorted(e))] if isinstance(e, tuple) else e for e in roots]
        if sorted(result) != list(range(len(self.blocks))):
            raise ValueError("the sweep must name every core edge block exactly once")
        return result

    def state_boundary(self, order=None):
        order = self.block_order(order)
        n = len(self.tables)
        boundary = [set() for _ in self.blocks]
        for i in range(n):
            if self.owners[i-1] != self.owners[i]:
                boundary[self.owners[i-1]].add(i)
                boundary[self.owners[i]].add(i)
        before = set()
        width = 0
        for j in order:
            width = max(width, len(before | boundary[j]))
            before ^= boundary[j]
        return boundary, width

    def block_tensor(self, j, boundary, pins, tables):
        block = self.blocks[j]
        n = len(self.tables)
        marks = tuple(block.marks)
        if not marks:
            return {(): block.mass({}, pins)}
        if len(marks) == n:
            runs = [list(range(n))]
        else:
            runs = []
            for i in marks:
                if self.owners[i-1] == j:
                    continue
                run = [i]
                while self.owners[(run[-1]+1) % n] == j:
                    run.append((run[-1]+1) % n)
                runs.append(run)
        terminal_index = {site: i for i, site in enumerate(boundary)}
        tensor = defaultdict(int)
        for b in product(BITS, repeat=len(marks)):
            selected = dict(zip(marks, b))
            weight = block.mass({i: PIN[v] for i, v in selected.items()}, pins)
            if not weight:
                continue
            factors = []
            for run in runs:
                m = IDENTITY
                for i in run:
                    m = matrix_product(m, tables[i][selected[i]])
                if len(marks) == n:
                    weight *= m[0]+m[3]
                else:
                    factors.append((terminal_index[run[0]], terminal_index[(run[-1]+1) % n], m))
            for states in product(BITS, repeat=len(boundary)):
                tensor[states] += weight * prod(m[2*states[left]+states[right]] for left, right, m in factors)
        return tensor

    def sweep_mass(self, order, pins, tables, scales):
        order = self.block_order(order)
        pins = self.pins(pins)
        boundaries, _ = self.state_boundary(order)
        previous = ()
        masses = {(): 1}
        for j in order:
            local = tuple(sorted(boundaries[j]))
            tensor = self.block_tensor(j, local, pins, tables)
            combined = tuple(sorted(set(previous).union(local)))
            following = tuple(sorted(set(previous).symmetric_difference(local)))
            p_idx, f_idx, l_idx = [[combined.index(i) for i in indices]
                                   for indices in (previous, following, local)]
            updated = defaultdict(int)
            for bits in product(BITS, repeat=len(combined)):
                old = masses.get(tuple(bits[i] for i in p_idx), 0)
                weight = tensor.get(tuple(bits[i] for i in l_idx), 0)
                if weight and old:
                    updated[tuple(bits[i] for i in f_idx)] += old * weight
            masses, previous = updated, following
        return self.scalar * prod(scales) * masses.get((), 0)

    def full_mass(self, order=None, pins=None):
        """Integrate whole planar blocks in order, retaining all open private state bits."""
        return self.sweep_mass(order, pins, self.tables, self.scales)

    def cut_interval(self, stride=22, order=None, pins=None):
        cuts, _, deleted = split_cycle(self.law, stride)
        tables, scales = list(self.tables), list(self.scales)
        for i in cuts:
            tables[i] = ((1, 1, 1, 1),) * 2
            scales[i] = 1 << len(self.law.transfers[i].packet.helpers)
        upper = self.sweep_mass(order, pins, tables, scales)
        return COLD ** deleted * upper, upper

    def draw(self, order=None, rng=None, *, pins=None):
        """Exact uncut native draw using pinned block sweeps and the actual cycle conditional."""
        rng = SystemRandom() if rng is None else rng
        order, pins = self.block_order(order), self.pins(pins)
        mass = self.full_mass(order, pins)
        if not mass:
            raise ValueError("the requested native support is empty")
        word = dict(self.law.core.fixed)
        word.update((v, rng.randrange(2)) for v in self.free)
        for vertices in nx.connected_components(self.graph):
            root = min(vertices)
            word[root] = 0 if root == 0 else rng.randrange(2)
            for a, b in nx.bfs_edges(self.graph, root):
                e = tuple(sorted((a, b)))
                if e not in pins:
                    one = self.full_mass(order, pins | {e: 1})
                    pins[e] = int(coin(one/mass, rng))
                    mass = one if pins[e] else mass-one
                word[b] = word[a] ^ pins[e]
        word.pop(0, None)
        return self.law.complete(word, COLD, None, rng)


class WindowNetwork:
    """An incidence variable is the geometric difference on its own named edge."""

    def __init__(self, model, stride, absorb):
        self.model = model
        cuts, self.windows, self.deleted = split_cycle(model.law, stride)
        self.closed = not cuts
        self.first_window = len(model.blocks)
        self.nodes = tuple(range(self.first_window + len(self.windows)))
        self.ends = {i: (model.owners[i], self.first_window+j) for j, sites in enumerate(self.windows) for i in sites}
        self.scale = model.scalar * cut_helper_factor(model.law, cuts) * prod(model.scales[i] for i in self.ends)
        self.edge_messages = defaultdict(dict)
        self.common_matrices = {}
        if absorb:
            for i in tuple(self.ends):
                a, b = model.tables[i]
                if all(x*b[0] == y*a[0] for x, y in zip(a, b)):
                    d = gcd(a[0], b[0])
                    zero, one = a[0]//d, b[0]//d
                    self.common_matrices[i] = tuple(x//zero for x in a)
                    owner, _ = self.ends.pop(i)
                    self.edge_messages[owner][i] = zero, one

    def factor(self, node, messages, pins):
        if node < self.first_window:
            return self.model.blocks[node].mass(self.edge_messages[node] | messages, pins)
        m = IDENTITY
        for i in self.windows[node-self.first_window]:
            if i in self.common_matrices:
                table = self.common_matrices[i]
            else:
                pair = messages.get(i, ONES)
                table = tuple(pair[0]*a+pair[1]*b for a, b in zip(*self.model.tables[i]))
            m = matrix_product(m, table)
        return m[0]+m[3] if self.closed else sum(m)

    def routes(self, forest=None):
        tree = nx.Graph()
        tree.add_nodes_from(self.nodes)
        sets = nx.utils.UnionFind(self.nodes)
        candidates = self.ends if forest is None else forest
        for i in candidates:
            if i not in self.ends:
                raise ValueError("unknown retained incidence in the supplied forest")
            a, b = self.ends[i]
            if sets[a] != sets[b]:
                sets.union(a, b)
                tree.add_edge(a, b, site=i)
            elif forest is not None:
                raise ValueError("the supplied incidence forest contains a cycle")
        tree_sites = {d["site"] for _, _, d in tree.edges(data=True)}
        at = {v: [] for v in self.nodes}
        across = {i: [] for i in tree_sites}
        for chord in sorted(self.ends.keys()-tree_sites):
            a, b = self.ends[chord]
            if sets[a] != sets[b]:
                raise ValueError("the supplied forest does not span the incidence components")
            route = nx.shortest_path(tree, a, b)
            for node in route:
                at[node].append(chord)
            for u, v in zip(route, route[1:]):
                across[tree[u][v]["site"]].append(chord)
        return tree, at, across

    def interval(self, forest=None, pins=None):
        pins = self.model.pins(pins)
        tree, at, across = self.routes(forest)
        answer = self.scale
        for component in nx.connected_components(tree):
            root = min(component)
            parent = {v: a for a, v in nx.bfs_edges(tree, root)}
            messages = {}
            for node in reversed([root, *parent]):
                edge = tree[node][parent[node]]["site"] if node in parent else None
                children = [v for v in tree[node] if v != parent.get(node)]
                outgoing = defaultdict(int)
                for bits in product(BITS, repeat=len(at[node])):
                    chords = dict(zip(at[node], bits))
                    incoming = {i: PIN[b] for i, b in chords.items() if node in self.ends[i]}
                    for child in children:
                        site = tree[node][child]["site"]
                        label = tuple(chords[i] for i in across[site])
                        incoming[site] = tuple(messages[child][b, label] for b in BITS)
                    key = tuple(chords[i] for i in across[edge]) if edge is not None else ()
                    output_bits = BITS if edge is not None else (0,)
                    for b in output_bits:
                        if edge is not None:
                            incoming[edge] = PIN[b]
                        outgoing[b, key] += self.factor(node, incoming, pins)
                messages[node] = outgoing
                for child in children:
                    del messages[child]
            answer *= messages[root][0, ()]
        return COLD ** self.deleted * answer, answer
