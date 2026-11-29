"""Recover the Euler parity system, score any prescribed pivot word, and evaluate local cut characters."""

from collections import Counter, defaultdict
from copy import copy
from fractions import Fraction

import networkx as nx

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from joint_pivot_bias_and_exterior_gram import opposition
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from zero_loss_moments_on_the_printed_five_row_source import spin_maps


def xor_basis(vectors):
    """Echelon rows with generating masks, together with a basis of the dependencies."""
    rows = {}
    dependencies = []
    for i, vector in enumerate(vectors):
        tag = 1 << i
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in rows:
                rows[pivot] = vector, tag
                break
            mask, used = rows[pivot]
            vector ^= mask
            tag ^= used
        else:
            dependencies.append(tag)
    return [rows[i] for i in sorted(rows, reverse=True)], dependencies


def reduce_mask(value, basis):
    witness = 0
    for row, tag in basis:
        if value & (1 << (row.bit_length()-1)):
            value ^= row
            witness ^= tag
    return value, witness


def affine_fiber(equations, width, rng=None):
    """Count affine solutions and return one, uniformly when a random generator is supplied."""
    basis = {}
    for mask, bit in equations:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = mask, bit
                break
            other, phase = basis[pivot]
            mask ^= other
            bit ^= phase
        else:
            if bit:
                return 0, None
    point = 0 if rng is None else rng.getrandbits(width)
    for pivot in sorted(basis):
        mask, bit = basis[pivot]
        if ((point & mask).bit_count() % 2) != bit:
            point ^= 1 << pivot
    return 1 << (width - len(basis)), point


class EulerParitySource:
    def __init__(self, rows, designation=None):
        self.rows = tuple(tuple(row) for row in rows)
        self.groups = role_rows(self.rows, designation)
        degrees = Counter(abs(x) for group in self.groups.values() for _,a,b in group for x in (a,b))
        if not set(degrees.values()) <= {1, 2}:
            raise ValueError("exterior sites must occur once or twice")
        self.private = []
        self.core = {}
        adjacency = defaultdict(list)
        self.edges = defaultdict(list)
        for pivot, group in self.groups.items():
            core = []
            for signed_p, a, b in group:
                u, v = abs(a), abs(b)
                rhs = opposition(a, b) ^ (signed_p < 0)
                if degrees[u] != degrees[v]:
                    raise ValueError("a row mixes private and repeated exterior sites")
                if degrees[u] == 1:
                    self.private.append((pivot, u, v, rhs))
                    continue
                core.append((u, v, rhs))
                adjacency[u].append((v, signed_p, a, b, rhs))
                adjacency[v].append((u, signed_p, a, b, rhs))
                self.edges[u].append(pivot)
                self.edges[v].append(pivot)
            if len(core) != 2:
                raise ValueError("every Euler pivot must have two core rows")
            self.core[pivot] = core
        if any(len(neighbors) != 2 or neighbors[0][0] == neighbors[1][0]
               for neighbors in adjacency.values()):
            raise ValueError("the repeated exterior sites must form a simple cycle")
        start = min(adjacency)
        self.tour = []
        previous, current = None, start
        while True:
            target, signed_p, a, b, rhs = next(edge for edge in adjacency[current] if edge[0] != previous)
            self.tour.append((current, target, signed_p, a, b, rhs))
            previous, current = current, target
            if current == start:
                break
        if len(self.tour) != len(adjacency):
            raise ValueError("the core exterior edges must form one simple cycle")
        self.charge = {p: first[2] ^ second[2] for p, (first, second) in self.core.items()}
        by_scope = {frozenset(map(abs,row)):row for row in self.rows}
        self.middle = {p:by_scope[frozenset((p, u, v))][1] for p, (_, (u, v, _)) in self.core.items()}

    def word(self, pivots, exceptional=0):
        """Return zero ordinary loss and the minimum possible number of even rows."""
        if set(pivots) != set(self.groups) or any(x not in (0, 1) for x in pivots.values()):
            raise ValueError("one received bit per pivot is required")
        if not 0 <= exceptional < len(self.tour):
            raise ValueError("unknown tour row")
        odd_charge = sum(self.charge.values()) % 2
        core_bits = {self.tour[0][0]: 0}
        for i, (u, v, p, _, _, rhs) in enumerate(self.tour):
            bit = core_bits[u] ^ pivots[abs(p)] ^ rhs ^ (odd_charge and i == exceptional)
            if v in core_bits and core_bits[v] != bit:
                raise ArithmeticError("corrected tour did not close")
            core_bits[v] = bit
        if odd_charge:
            _, _, p, a, b, _ = self.tour[exceptional]
            if (pivots[abs(p)] == (p < 0) and core_bits[abs(a)] == (a < 0)
                    and core_bits[abs(b)] == (b < 0)):
                core_bits = {v: 1-bit for v, bit in core_bits.items()}
        word = dict(pivots) | core_bits
        for p,u,v,rhs in self.private:
            word[u], word[v] = 0, rhs ^ pivots[p]
        if loss(self.rows, word):
            raise ArithmeticError("the Euler completion failed an original row")
        return word, odd_charge

    def host(self):
        graph = nx.Graph()
        graph.add_nodes_from(self.groups)
        for u, v in self.edges.values():
            if u == v or graph.has_edge(u, v):
                raise ValueError("this host operation requires a simple four-regular graph")
            graph.add_edge(u, v)
        return graph

    def synchronized_pairs(self):
        """Return successive quadratic features, with the sign forced between each pair."""
        half = len(self.tour) // 2
        if any(abs(row[2]) != abs(other[2]) for row, other in zip(self.tour[:half], self.tour[half:])):
            raise ValueError("the two halves of this tour do not repeat the pivot order")
        steps = []
        for row, other in zip(self.tour[:half], self.tour[half:]):
            left = tuple(sorted((row[0], other[0])))
            right = tuple(sorted((row[1], other[1])))
            steps.append((left, right, row[-1] ^ other[-1]))
        return steps

    def split_host(self):
        """One vertex per signed core row, one labeled edge per raw repeated variable or pivot."""
        visits = defaultdict(list)
        graph = nx.Graph()
        for i, (u, _, p, _, _, rhs) in enumerate(self.tour):
            visits[abs(p)].append(i)
            graph.add_edge((i-1) % len(self.tour), i, name=u)
            graph.add_node(i, charge=rhs)
        for p,(i,j) in visits.items():
            if graph.has_edge(i,j):
                raise ValueError("a pivot cannot occupy consecutive visits")
            graph.add_edge(i,j,name=p)
        return graph


def printed_word(printed, received_pivots):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    pivots = {v: received_pivots[abs(actual)] ^ (actual < 0) for v,actual in mapping.items()
              if abs(actual) in received_pivots}
    if len(pivots) != len(received_pivots):
        raise ValueError("unrecognized received pivot")
    source = EulerParitySource(rows, pivots)
    raw, even = source.word(pivots)
    return _physical_word(printed, rows, decorated, mapping, raw, 0), even


def pinned_printed_word(printed, fixed, designated_names=None):
    """Extend physical prefix values using only the received rows and optional pivot names."""
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    pivots = None if designated_names is None else {v for v,a in mapping.items() if abs(a) in designated_names}
    if designated_names is not None and len(pivots) != len(designated_names):
        raise ValueError("unrecognized received pivot")
    model = ChargeMoments(EulerParitySource(rows, pivots)).native_section(decorated, mapping)
    result = model.extend(fixed)
    if result is not None and loss(printed, result[0]):
        raise ArithmeticError("a clamped literal-section word failed a printed row")
    return result


class ChargeMoments:
    """Low-degree charged cut moments in spin coordinates, including independent private signs."""
    def __init__(self, source):
        self.source = source
        self.vertices = sorted(source.groups)
        self.core_index = {e:i for i,e in enumerate(sorted(source.edges))}
        self.substitution = {e:(1<<i, 0) for e,i in self.core_index.items()}
        self.charges = sum(source.charge[p] << i for i,p in enumerate(self.vertices))
        boundaries = []
        for p in self.vertices:
            first, second = source.core[p]
            a,b,rhs = first
            mask = (1<<self.core_index[a]) ^ (1<<self.core_index[b])
            self.substitution[p] = mask, rhs
            boundaries.append(mask ^ (1<<self.core_index[second[0]]) ^ (1<<self.core_index[second[1]]))
        self.cut_basis, dependencies = xor_basis(boundaries)
        if dependencies != [(1 << len(self.vertices)) - 1]:
            raise ValueError("the four-edge host must be connected")
        for j,(p,u,v,rhs) in enumerate(source.private):
            a,b,phase = source.core[p][0]
            coin = 1 << (len(self.core_index) + j)
            self.substitution[u] = coin ^ (1<<self.core_index[a]), 0
            self.substitution[v] = coin ^ (1<<self.core_index[b]), phase ^ rhs
        self.boundaries = dict(zip(self.vertices, boundaries))
        self.old_substitution = self.substitution
        self.width = len(self.core_index) + len(source.private)

    def character(self, sites):
        mask = phase = 0
        for name in sites:
            m, b = self.substitution[abs(name)]
            mask ^= m
            phase ^= b ^ (name < 0)
        return mask, phase

    def small_shore(self, mask):
        remainder, shore = reduce_mask(mask, self.cut_basis)
        if remainder:
            return None
        n = len(self.vertices)
        if 2*shore.bit_count() == n and self.charges.bit_count() % 2:
            raise ValueError("odd charge at a half cut lies outside the guaranteed degree window")
        if 2*shore.bit_count() > n:
            shore ^= (1<<n) - 1
        return shore

    def value(self, mask, phase=0):
        shore = self.small_shore(mask)
        if shore is None:
            return 0
        sign = phase ^ ((shore & self.charges).bit_count() % 2)
        return 1 - 2*sign

    def moment(self, sites):
        return self.value(*self.character(sites))

    def condition(self, bits):
        return ConditionalCharges(self, bits)

    def native_section(self, decorated, mapping=None):
        """Pull canonical or signed-renamed physical literals back along the odd-row section."""
        section = copy(self)
        section.substitution = {}
        for i, (old_mask, sign) in enumerate(spin_maps(self.source.rows, decorated, 0), 1):
            if old_mask:
                old = old_mask.bit_length()
                if old not in self.old_substitution:
                    continue
                mask, phase = self.old_substitution[old]
            else:
                mask, phase = 0, 0
            target = i if mapping is None else mapping[i]
            section.substitution[abs(target)] = mask, phase ^ (sign < 0) ^ (target < 0)
        return section

    def defect_fiber(self, fixed, defect, perfect=False, rng=None):
        """Count one switched-charge sector, optionally forcing zero native loss."""
        if any(bit not in (0, 1) for bit in fixed.values()):
            raise ValueError("pins require Boolean values")
        if (defect is not None) != bool(self.charges.bit_count() % 2):
            raise ValueError("an odd total charge requires one switched vertex")
        if defect is not None and defect not in self.boundaries:
            raise ValueError("unknown switched vertex")
        eqs = [(mask, self.source.charge[p] ^ (p == defect)) for p,mask in self.boundaries.items()]
        for name, bit in fixed.items():
            mask, phase = self.character([name])
            eqs.append((mask, bit ^ phase))
        if perfect and defect is not None:
            middle = self.source.middle[defect]
            mask, phase = self.old_substitution[abs(middle)]
            eqs.append((mask, 1 ^ (middle < 0) ^ phase))
        return affine_fiber(eqs, self.width, rng)

    def decoded(self, point):
        return {i:phase ^ ((point & mask).bit_count() % 2) for i,(mask,phase) in self.substitution.items()}

    def extend(self, fixed):
        """Find a perfect word in the literal section at the specified pins, if one defect suffices."""
        choices = self.vertices if self.charges.bit_count() % 2 else (None,)
        for defect in choices:
            _, point = self.defect_fiber(fixed, defect, perfect=True)
            if point is not None:
                return self.decoded(point), defect
        return None

    def perfect_sector(self, fixed, rng):
        """Exact size and uniform word of the clamped perfect sector with the minimum parity loss."""
        choices = self.vertices if self.charges.bit_count() % 2 else (None,)
        sizes = [(defect, self.defect_fiber(fixed, defect, perfect=True)[0]) for defect in choices]
        total = sum(size for _,size in sizes)
        if not total:
            return 0, None, None
        ticket = rng.randrange(total)
        for defect,size in sizes:
            if ticket < size:
                _, point = self.defect_fiber(fixed, defect, perfect=True, rng=rng)
                return total, self.decoded(point), defect
            ticket -= size
        raise ArithmeticError("counted sector choices did not cover the sampled rank")


class ConditionalCharges:
    """Exact affine conditioning within the small-cut degree window, including zero prefixes."""
    def __init__(self, model, bits):
        self.model = model
        if any(v not in (0, 1) for v in bits.values()):
            raise ValueError("conditioned sites require zero-one values")
        self.rows = []
        quotient = []
        for site, bit in bits.items():
            mask, phase = model.character([site])
            self.rows.append((mask, phase ^ bit))
            quotient.append(reduce_mask(mask, model.cut_basis)[0])
        self.basis, dependencies = xor_basis(quotient)
        self.sensitive = 0
        consistent = True
        for dep in dependencies:
            mask, phase = self._combined(0, 0, dep)
            self.sensitive |= self.model.small_shore(mask)
            consistent &= self.model.value(mask, phase) == 1
        self.mass = Fraction(1, 1 << len(self.basis)) if consistent else Fraction(0)

    def _combined(self, mask, phase, chosen):
        while chosen:
            bit = chosen & -chosen
            row, sign = self.rows[bit.bit_length()-1]
            mask ^= row
            phase ^= sign
            chosen ^= bit
        return mask, phase

    def moment(self, sites):
        if not self.mass:
            raise ValueError("conditioning requires a positive prefix")
        mask, phase = self.model.character(sites)
        quotient = reduce_mask(mask, self.model.cut_basis)[0]
        remainder, used = reduce_mask(quotient, self.basis)
        return 0 if remainder else self.model.value(*self._combined(mask, phase, used))


def robust_remainder(graph, marked):
    """Peel small shores of cuts of size at most two and record their actual boundary prices."""
    spent = set(marked)
    if not spent <= set(graph):
        raise ValueError("unknown marked vertex")
    audit = []
    while len(graph) - len(spent) >= 2:
        rest = graph.subgraph(set(graph) - spent)
        pieces = list(nx.connected_components(rest))
        if len(pieces) == 1:
            leaf = next((v for v,d in rest.degree() if d <= 2), None)
            if leaf is not None:
                pieces = [{leaf}, set(rest)-{leaf}]
            else:
                cut = nx.minimum_edge_cut(rest)
                if len(cut) >= 3:
                    break
                split = rest.copy()
                split.remove_edges_from(cut)
                pieces = list(nx.connected_components(split))
        added = min(pieces, key=lambda part: (len(part), min(part)))
        before = nx.cut_size(graph, spent)
        spent.update(added)
        after = nx.cut_size(graph, spent)
        audit.append((len(added), before, after))
    return set(graph)-spent, audit
