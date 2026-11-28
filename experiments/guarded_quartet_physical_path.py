"""Exact full conditioning of the printed XOR path on the registered guarded quartet evidence."""

from collections import defaultdict
from copy import copy
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import lcm, prod
from random import SystemRandom

from affine_path_uniform_filter import guarded
from affine_physical_xor_path import from_affine_clauses, local_interval, sites
from compressing_native_right_extension_messages import reduce_equations
from contracting_open_xor_spacers import COLOR_RATE, contracted_trial
from helper_summed_affine_switch_walk import quartet_rows
from known_parent_xor_gas import BITS, WeightedGas, chart_factors, chart_selector
from passive_packet_perfect_sample import weighted_index
from reading_one_affine_path_syndrome import evidence, syndrome_word
from xor_output_parity_path import parity_suffix
from xor_output_pin_resets import ordered_path


def scatter(word, edges):
    return sum(((word >> j) & 1) << edge for j, edge in enumerate(edges))


def gather(word, edges):
    return sum(((word >> edge) & 1) << j for j, edge in enumerate(edges))


@dataclass(frozen=True)
class Cell:
    roots: tuple
    edges: tuple
    # At each switch and each boundary assignment, all distinct private output patterns.
    patterns: tuple


class PacketCode:
    def __init__(self, width, fixed, cells, joint_cells=()):
        self.width, self.fixed, self.cells = width, fixed, tuple(cells)
        self.roots = tuple(sorted({v for cell in self.cells for v in cell.roots}))
        self.joint_cells = frozenset(joint_cells)
        self.root_group = {v: (v,) for v in self.roots}
        paired = set()
        for i in self.joint_cells:
            if i not in range(len(self.cells)):
                raise ValueError("invalid joint boundary packet")
            group = self.cells[i].roots
            if len(group) != 2 or paired.intersection(group):
                raise ValueError("the joint boundary pairs must be disjoint")
            paired.update(group)
            self.root_group.update(dict.fromkeys(group, group))
        self.root_groups = tuple(dict.fromkeys(self.root_group[v] for v in self.roots))
        self.single_roots = tuple(v for v in self.roots if v not in paired)
        covered = set(fixed[0])
        if covered != set(fixed[1]) or not any(fixed[0][j] != fixed[1][j] for j in covered):
            raise ValueError("fixed coordinates must distinguish the switch sectors")
        if any(bit not in BITS for sector in fixed for bit in sector.values()):
            raise ValueError("invalid fixed syndrome")
        self.position = {}
        self.inverse = []
        for i, cell in enumerate(self.cells):
            if len(set(cell.roots)) != len(cell.roots) or len(set(cell.edges)) != len(cell.edges):
                raise ValueError("duplicate cell boundary or edge")
            if covered.intersection(cell.edges):
                raise ValueError("a physical syndrome belongs to two packets")
            covered.update(cell.edges)
            self.position.update({edge: (i, j) for j, edge in enumerate(cell.edges)})
            inverse = []
            for layer in cell.patterns:
                if len(layer) != 1 << len(cell.roots) or not all(layer):
                    raise ValueError("each local boundary needs a nonempty table")
                row = {}
                for boundary, options in enumerate(layer):
                    for word in options:
                        if word < 0 or word >> len(cell.edges) or word in row:
                            raise ValueError("each local syndrome must identify its boundary and private word")
                        row[word] = boundary
                inverse.append(row)
            if len(inverse) != 2:
                raise ValueError("expected two switch sectors")
            self.inverse.append(inverse)
        if covered != set(range(width)):
            raise ValueError("the packets must cover the physical path")

    def fixed_word(self, switch):
        return sum(bit << j for j, bit in self.fixed[switch].items())

    def decode(self, word):
        if word < 0 or word >> self.width:
            return None
        for y in BITS:
            if all(((word >> j) & 1) == v for j, v in self.fixed[y].items()):
                break
        else:
            return None
        roots, packets = {}, {}
        for i, cell in enumerate(self.cells):
            local = gather(word, cell.edges)
            boundary = self.inverse[i][y].get(local)
            if boundary is None:
                return None
            for j, v in enumerate(cell.roots):
                value = (boundary >> j) & 1
                if roots.setdefault(v, value) != value:
                    return None
            packets[i] = local
        return y, roots, packets

    def full_words(self, switch):
        for values in product(BITS, repeat=len(self.roots)):
            roots = dict(zip(self.roots, values))
            options = [cell.patterns[switch][boundary_word(cell, roots)] for cell in self.cells]
            for words in product(*options):
                yield self.fixed_word(switch) | sum(scatter(w, cell.edges) for w, cell in zip(words, self.cells))


def boundary_word(cell, roots):
    return sum(roots[v] << j for j, v in enumerate(cell.roots))


def choose_option(options, rng):
    scale = lcm(*(p.denominator for _, p in options))
    weights = [p.numerator*(scale//p.denominator) for _, p in options]
    return options[weighted_index(weights, rng)][0]


def alternating_rows(n):
    rows = quartet_rows(n)
    for i in range(0, len(rows), 8):
        a, b, c = rows[i]
        rows[i] = (a, -b, c)
    return rows


def quartet_code(path_order, alternating=False):
    k = len(path_order)
    if k == 0 or k % 455 or set(path_order) != set(range(k)):
        raise ValueError("expected 455 syndrome coordinates per eight quartets")
    n = 8*k//455
    old = [(1, 2*s, 3*t) for s, t in product((-1, 1), repeat=2)]
    def local_tables(rows):
        guards = guarded(rows, 3, 0)
        return tuple(tuple(tuple(syndrome_word(guards, (u & 1) | (z << 1) | (y << 3) | ((u >> 1) << 4))
                                 for u in range(32)) for z in range(4)) for y in BITS)
    tables = local_tables(old)
    paired = range(0, n, 2) if alternating else ()
    paired_tables = local_tables([(1, 2, -3), *old[1:]]) if alternating else tables
    calibrators = 7*(n//8)
    fixed = tuple({path_order[j]: (syndrome_word([(1, 1, 1)], y) >> (j % 7)) & 1
                   for j in range(calibrators)} for y in BITS)
    cells = [Cell((i, (i+1) % n), tuple(path_order[calibrators+56*i:calibrators+56*(i+1)]),
                  paired_tables if i in paired else tables)
             for i in range(n)]
    return PacketCode(k, fixed, cells, paired)


def recognize_quartet(path_order, rows):
    """Recognize the registered row space or certify its packet structure after reordering."""
    k = len(path_order)
    if not k or k % 455:
        raise ValueError("the length does not encode an integral guarded quartet cycle")
    n = 8*k//455
    basis = reduce_equations(rows)
    for alternating, make_rows in ((False, quartet_rows), (True, alternating_rows)):
        canonical = evidence(guarded(make_rows(n), 2*n, n//8))
        for order in (tuple(path_order), tuple(reversed(path_order))):
            if reduce_equations((sum(1 << order[j] for j in sites(mask)), rhs) for mask, rhs in canonical) == basis:
                return quartet_code(order, alternating)
    if basis is not None:
        for order in (tuple(path_order), tuple(reversed(path_order))):
            code = packet_certificate(order, basis)
            if code is not None:
                return code
    raise ValueError("the supplied affine observations do not have a certified guarded quartet structure")


def packet_certificate(order, basis):
    """Recover independent decoded sites and certify equal boundary weight histograms from the equations."""
    k, n = len(order), 8*len(order)//455
    forms = [(1 << i, 0) for i in range(k)]
    for row, rhs in basis:
        pivot = row.bit_length()-1
        forms[pivot] = (row ^ (1 << pivot), rhs)
    triples, origin, occurrences = [], {}, defaultdict(set)
    first_switch = forms[order[0]][0]
    if not first_switch:
        return None
    for j in range(k//7):
        cell = (j-n//8)//8 if j >= n//8 else -1
        singleton = [forms[order[7*j+s]] for s in (0, 1, 3)]
        for mask, rhs in singleton:
            if not mask:
                return None
            origin.setdefault(mask, rhs)
            occurrences[mask].add(cell)
        # Verify every seven-coordinate word on the entire observed affine fiber.
        for subset in range(1, 8):
            mask, rhs = 0, 1 ^ (subset.bit_count() % 2)
            for h in sites(subset):
                mask ^= singleton[h][0]
                rhs ^= singleton[h][1]
            if (mask, rhs) != forms[order[7*j+subset-1]]:
                return None
        triples.append(tuple((mask, int(rhs != origin[mask])) for mask, rhs in singleton))
    rank = len(reduce_equations((mask, 0) for mask in origin))
    if rank != len(origin) or rank != k-len(basis) or occurrences[first_switch] != set(range(-1, n)):
        return None
    if any(-1 in use for v, use in occurrences.items() if v != first_switch):
        return None
    ordinary = {v: use for v, use in occurrences.items() if v != first_switch}
    if any(len(use) not in (1, 2) for use in ordinary.values()):
        return None
    shared = {v: j for j, v in enumerate(v for v, use in ordinary.items() if len(use) == 2)}
    fixed = [{}, {}]
    for j, row in enumerate(triples[:n//8]):
        literals = [(-1 if neg else 1) for _, neg in row]
        for y in BITS:
            word = syndrome_word([literals], y)
            fixed[y].update({order[7*j+h]: (word >> h) & 1 for h in range(7)})
    cells = []
    for i in range(n):
        boundary = [v for v in shared if i in ordinary[v]]
        hidden = [v for v, use in ordinary.items() if use == {i}]
        if len(boundary) != 2 or len(hidden) != 5:
            return None
        labels = {v: j+1 for j, v in enumerate([first_switch]+boundary+hidden)}
        start = n//8+8*i
        literals = [tuple((-1 if neg else 1)*labels[v] for v, neg in row) for row in triples[start:start+8]]
        options = tuple(tuple(tuple(syndrome_word(literals, y | (z << 1) | (u << 3)) for u in range(32))
                              for z in range(4)) for y in BITS)
        if any(len({tuple(sorted(w.bit_count() for w in row)) for row in layer}) != 1 for layer in options):
            return None
        cells.append(Cell(tuple(shared[v] for v in boundary), order[7*start:7*(start+8)], options))
    return PacketCode(k, tuple(fixed), cells)


def host_bound(coupling):
    if coupling < 3:
        raise ValueError("the selector strip requires J >= 3")
    selectors = 1204+336*120
    spacers = 8072+max(2016, 32*coupling+1010+F(2, 96))+336*1008
    return F(selectors, 2**96) + spacers/(102400*(F(63, 8)*coupling+F(9, 2)))


class PhysicalPacketPath:
    def __init__(self, local, code):
        self.local, self.stage, self.code = local, local.stage, code
        st = self.stage
        if len(st.edge_groups) != code.width or st.syndromes:
            raise ValueError("expected one originally free physical parity per code coordinate")
        self.edges = tuple(range(code.width))
        self.copies = len(st.edge_groups[0])
        self.signs = sum((sum(st.base.groups[g].table[0] for g in groups) % 2) << i
                         for i, groups in enumerate(st.edge_groups))
        self.reference_pairs = []
        for b in BITS:
            lam = st.base.penalty
            p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
            mean = (1-2*p)**self.copies
            self.reference_pairs.append(((1+mean)/2, (1-mean)/2))
        self.free_reference = tuple(st.source.reference(b) for b in BITS)
        self._edge_reference = lru_cache(maxsize=10*code.width)(self.edge_reference)
        self._table = lru_cache(maxsize=16*len(code.cells)+1)(self.table)
        self._ports = None

    def ports(self):
        if self._ports is None:
            st = self.stage
            zones = [frozenset().union(*(st.zones[j] for j in cell.edges)) for cell in self.code.cells]
            neighbors = defaultdict(set)
            for cell, zone in zip(self.code.cells, zones):
                for root in cell.roots:
                    neighbors[self.code.root_group[root]].update(zone)
            joined = [zone.union(*(neighbors[self.code.root_group[v]] for v in cell.roots))
                      for cell, zone in zip(self.code.cells, zones)]
            ports = []
            for v, physical in enumerate(st.at):
                indices = {self.code.position[j][0] for j in physical if j in self.code.position}
                ports.append(st.port(v).union(*(joined[i] for i in indices))-{v})
            self._ports = tuple(ports)
        return self._ports

    def table(self, phase, switch, index, boundary):
        cell = self.code.cells[index]
        even, odd = self.reference_pairs[phase]
        offset = gather(self.signs, cell.edges) if phase else 0
        options = cell.patterns[switch][boundary]
        weights = tuple((odd/even)**(word ^ offset).bit_count() for word in options)
        return options, weights, sum(weights)

    def edge_reference(self, i, phase, inputs):
        st = self.stage
        h = dict(zip(st.scopes[i], inputs))
        tables = st.tables(i, (phase,)*st.base.n, h, {}, ())
        return parity_suffix(st.pairs(i, tables))[0]

    def clamped(self, edges, word):
        """A view with fresh target-dependent denominators and the ordinary one-edge host."""
        st = self.stage
        view = copy(st)
        targets = [None]*len(st.members)
        for i in edges:
            targets[i] = (word >> i) & 1
        view.targets = tuple(targets)

        def denominator(i, b, inputs):
            if targets[i] is None:
                return st._block_ref(i, b, inputs)
            return self._edge_reference(i, b, inputs)[targets[i]]

        view._block_ref = denominator
        return view

    def label(self, candidates, rng):
        """Erase the auxiliary phase after choosing the candidate by its canonical physical mass."""
        if len(candidates) == 1:
            return candidates[0][0]
        charts = [(label, PacketChart(self, b, y, roots, packets))
                  for label, y, roots, packets in candidates for b in BITS]
        gases = [chart.gas() for _, chart in charts]
        choose = chart_selector(gases, [chart.reference for _, chart in charts])
        while True:
            j = choose(rng)
            label, chart = charts[j]
            parts = gases[j].sample(gases[j].host, rng)
            tau, _ = self.stage.base.objects(chart.phase, frozenset().union(*parts))
            if chart.phase == int(2*sum(tau) > self.stage.base.n):
                return label

    def prepare_sampler(self):
        code = self.code

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            y = self.label([(y, y, {}, {}) for y in BITS], rng)
            roots, packets = {}, {}
            for group in code.root_groups:
                candidates = [(values, y, roots | dict(zip(group, values)), {})
                              for values in product(BITS, repeat=len(group))]
                roots.update(zip(group, self.label(candidates, rng)))
            word = code.fixed_word(y)
            for i, cell in enumerate(code.cells):
                options = cell.patterns[y][boundary_word(cell, roots)]
                packets[i] = self.label([(u, y, roots, packets | {i: u}) for u in options], rng)
                word |= scatter(packets[i], cell.edges)
            full = self.clamped(self.edges, word).prepare_full_sampler()
            return self.local.body.named_draw(*full(rng))
        return draw

    def count_interval(self, epsilon, switch=None):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1 or switch not in (None, 0, 1):
            raise ValueError("invalid relative error or switch")
        switches = BITS if switch is None else (switch,)
        n = self.stage.base.n
        if n > 1 and epsilon < F(4, 1 << n):
            value = sum(self.clamped(self.edges, word).exact_count()
                        for y in switches for word in self.code.full_words(y))
            return value, value
        lo = hi = 0
        for y, b in product(switches, BITS):
            chart = PacketChart(self, b, y, {}, {})
            gas = chart.gas()
            left = right = chart.reference
            for _, _, a, d in chart_factors(gas, epsilon/(8*len(gas.host))):
                left *= a
                right *= d
            lo += left
            hi += right
        retained = F(1) if n == 1 else 1-F(1, 1 << n)
        return self.stage.scale*lo*retained, self.stage.scale*hi

    def observation_probability(self, epsilon):
        lo, hi = self.count_interval(F(epsilon)/4)
        base_lo, base_hi = local_interval(self.stage, F(epsilon)/4)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def switch_probability(self, value, epsilon):
        lo, hi = self.count_interval(F(epsilon)/4, value)
        base_lo, base_hi = self.count_interval(F(epsilon)/4)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def atom_probability(self, parents, completion, epsilon):
        weight = self.stage.atom_weight(parents, completion)
        if not weight:
            return F(0), F(0)
        word = sum((sum(completion[1][g][0] for g in gs) % 2) << i
                   for i, gs in enumerate(self.stage.edge_groups))
        if self.code.decode(word) is None:
            return F(0), F(0)
        lo, hi = self.count_interval(epsilon)
        return F(weight, hi), min(F(1), F(weight, lo))


class PacketChart:
    def __init__(self, path, phase, switch, roots, packets):
        self.path, self.phase, self.switch = path, phase, switch
        self.roots, self.packets = dict(roots), dict(packets)
        code = path.code
        if not self.roots.keys() <= set(code.roots) or any(v not in BITS for v in self.roots.values()):
            raise ValueError("invalid boundary pin")
        if not self.packets.keys() <= set(range(len(code.cells))):
            raise ValueError("invalid packet pin")
        even, odd = path.reference_pairs[phase]
        mask = sum(1 << e for e in code.fixed[switch])
        distance = ((code.fixed_word(switch) ^ (path.signs if phase else 0)) & mask).bit_count()
        mass = path.free_reference[phase]*even**code.width*(odd/even)**distance
        self.root_tables = {}
        for v in code.single_roots:
            allowed = (roots[v],) if v in roots else BITS
            mass *= len(allowed)
            self.root_tables[(v,)] = tuple((((v, x),), F(1, len(allowed))) for x in allowed)
        for i, cell in enumerate(code.cells):
            allowed = []
            for z in range(1 << len(cell.roots)):
                if any(self.roots.get(v, (z >> j) & 1) != (z >> j) & 1 for j, v in enumerate(cell.roots)):
                    continue
                options, weights, total = path._table(phase, switch, i, z)
                if i in self.packets:
                    if not set(cell.roots) <= self.roots.keys():
                        raise ValueError("fix the two boundary bits before choosing a packet")
                    total = weights[options.index(self.packets[i])]
                assignment = tuple((v, (z >> j) & 1) for j, v in enumerate(cell.roots))
                allowed.append((assignment, total))
            if i in code.joint_cells:
                partition = sum(w for _, w in allowed)
                mass *= partition
                self.root_tables[cell.roots] = tuple((a, F(w, partition)) for a, w in allowed)
            else:
                partition = allowed[0][1]
                if any(w != partition for _, w in allowed):
                    raise ValueError("the reference packet mass depends on a free boundary bit")
                mass *= partition
        self.reference = mass

    def reads(self, component):
        st, code = self.path.stage, self.path.code
        edges = sorted({i for v in component for i in st.at[v] if i < code.width})
        cells = defaultdict(list)
        for edge in edges:
            if edge in code.position:
                i, slot = code.position[edge]
                cells[i].append((edge, slot))
        roots = {v for i in cells for v in code.cells[i].roots} - self.roots.keys()
        factors = [self.root_tables[group] for group in sorted({code.root_group[v] for v in roots})]
        return edges, cells, factors

    def projected(self, i, slots, roots):
        cell = self.path.code.cells[i]
        options, weights, total = self.path._table(self.phase, self.switch, i, boundary_word(cell, roots))
        if i in self.packets:
            options, weights, total = (self.packets[i],), (1,), 1
        probabilities = defaultdict(F)
        for word, weight in zip(options, weights):
            projection = sum(((word >> slot) & 1) << edge for edge, slot in slots)
            probabilities[projection] += F(weight, total)
        return tuple(probabilities.items())

    def activity(self, component):
        st = self.path.stage
        if 2*sum(v < st.base.n for v in component) > st.base.n:
            return F(0)
        edges, cells, factors = self.reads(component)
        mixtures = defaultdict(F)
        for assignment in product(*factors):
            roots = self.roots | {v: b for group, _ in assignment for v, b in group}
            root_probability = prod(p for _, p in assignment)
            tables = [self.projected(i, slots, roots) for i, slots in cells.items()]
            for choices in product(*tables):
                word = self.path.code.fixed_word(self.switch) | sum(z for z, _ in choices)
                mixtures[word] += root_probability*prod(p for _, p in choices)
        return sum(p*self.path.clamped(edges, w).activity(self.phase, component) for w, p in mixtures.items())

    def thin(self, component, rng):
        edges, cells, factors = self.reads(component)
        roots = self.roots | {v: b for factor in factors for v, b in choose_option(factor, rng)}
        word = self.path.code.fixed_word(self.switch)
        for i, slots in cells.items():
            word |= choose_option(self.projected(i, slots, roots), rng)
        stage = self.path.clamped(edges, word)
        if self.path.code.joint_cells:
            return contracted_trial(stage, self.phase, component, rng)
        return stage.trial(self.phase, component, rng) is not None

    def gas(self):
        st = self.path.stage
        rate = min(st.base.penalty, F(1, 2**96)) if st.base.n == 1 else st.base.penalty
        spacer_rate = st.theta*COLOR_RATE if self.path.code.joint_cells else st.theta
        rates = [rate]*st.base.n+[spacer_rate]*len(st.base.letters)
        return WeightedGas(self.path.ports(), rates, self.activity, self.thin)


def from_quartet_clauses(clauses, spacer, demand_after, equations, parent_pins=None, demand_step=None):
    target = from_affine_clauses(clauses, spacer, demand_after, {}, equations, parent_pins, demand_step)
    st = target.local.stage
    if not target.system.consistent:
        raise ValueError("the supplied observations are inconsistent")
    by_edge = {st.scopes[i]: i for i in range(len(st.edge_groups))}
    walk = ordered_path(st.count, by_edge)
    order = [by_edge[tuple(sorted(e))] for e in zip(walk, walk[1:])]
    code = recognize_quartet(order, target.system.basis)
    path = PhysicalPacketPath(target.local, code)
    if path.signs:
        raise ValueError("the registered reference requires unsigned aggregate XORs")
    return path
