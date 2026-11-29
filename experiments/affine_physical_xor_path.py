"""Full physical sampling and relative scoring under affine observations on edge parities."""

from collections import Counter
from fractions import Fraction as F
from functools import cached_property
from itertools import combinations, product
from math import comb, prod
from random import SystemRandom

from binary_column_base_packing import BasisEnvelope, maximum_packing
from compressing_native_right_extension_messages import reduce_equations
from interior_selector_marginal import A
from known_parent_xor_gas import BITS, chart_factors, chart_selector
from passive_packet_perfect_sample import coin
from redrawing_sat_words_from_clause_parities import affine_fibre
from xor_output_parity_path import ParityStage, from_parity_clauses, parity_suffix


def sites(mask):
    result = []
    while mask:
        bit = mask & -mask
        result.append(bit.bit_length()-1)
        mask ^= bit
    return tuple(result)


def parity(mask):
    return mask.bit_count() & 1


def write_parity(bits, entries, target, rng):
    pairs = [(1-prob, prob) for _, prob in entries]
    suffix = parity_suffix(pairs)
    for j, (v, _) in enumerate(entries):
        weights = [pairs[j][b]*suffix[j+1][target ^ b] for b in BITS]
        bits[v] = int(coin(weights[1]/sum(weights), rng))
        target ^= bits[v]


def weighted_stage_selector(weighted_stages):
    """Select a stage of one physical body by its canonical mass times its positive weight."""
    charts = [(stage, b, stage.gas(b), weight * stage.reference(b))
              for stage, weight in weighted_stages for b in BITS]
    choose = chart_selector([c[2] for c in charts], [c[3] for c in charts])

    def select(rng):
        while True:
            stage, phase, gas, _ = charts[choose(rng)]
            parts = gas.sample(gas.host, rng)
            tau, _ = stage.base.objects(phase, frozenset().union(*parts))
            if phase == int(2*sum(tau) > stage.base.n):
                return stage
    return select


def disjoint_stage_sampler(body, stages):
    """Draw the physical union of pairwise disjoint events on the same body."""
    select = weighted_stage_selector((stage, 1) for stage in stages)
    samplers = {}

    def draw(rng):
        stage = select(rng)
        if stage not in samplers:
            samplers[stage] = stage.prepare_full_sampler()
        return body.named_draw(*samplers[stage](rng))
    return draw


def local_interval(stage, epsilon):
    if stage.base.n != 1:
        return stage.count_interval(epsilon)
    # With one selector the half-size cap admits no selector defects in either chart.
    lo = hi = 0
    for phase in BITS:
        gas = stage.gas(phase)
        a = b = stage.reference(phase)
        for _, _, left, right in chart_factors(gas, epsilon/(8*len(gas.host))):
            a *= left
            b *= right
        lo += a
        hi += b
    return stage.scale*lo, stage.scale*hi


class AffineSystem:
    """Binary elimination after substituting the supplied local syndrome pins."""

    def __init__(self, width, rows, fixed):
        pins = sum(1 << j for j in fixed)
        values = sum(b << j for j, b in fixed.items())
        if any(j not in range(width) or b not in BITS for j, b in fixed.items()):
            raise ValueError('invalid fixed syndrome coordinate')
        reduced = []
        for mask, rhs in rows:
            if mask < 0 or mask >> width or rhs not in BITS:
                raise ValueError('invalid affine row')
            reduced.append((mask & ~pins, rhs ^ parity(mask & values)))
        basis = reduce_equations(reduced)
        self.consistent = basis is not None
        self.basis = basis or ()
        self.rank = len(self.basis)
        columns = {}
        for j, (mask, _) in enumerate(self.basis):
            for i in sites(mask):
                columns[i] = columns.get(i, 0) | (1 << j)
        self.columns = columns
        self.support = tuple(sorted(columns))
        self.mask = sum(1 << i for i in columns)
        self.nullity = len(columns)-self.rank
        self.banks = [[] for _ in self.basis]
        for i, column in columns.items():
            if column.bit_count() == 1:
                self.banks[column.bit_length()-1].append(i)

    def accepts(self, word):
        return self.consistent and all(parity(mask & word) == rhs for mask, rhs in self.basis)

    def solutions(self):
        if self.consistent:
            compact = [(sum(((mask >> i) & 1) << j for j, i in enumerate(self.support)), rhs)
                       for mask, rhs in self.basis]
            for x in affine_fibre(compact, len(self.support)):
                yield sum(((x >> j) & 1) << i for j, i in enumerate(self.support))

    def distance_from_bases(self, disjoint_masks):
        used = 0
        count = 0
        for block in disjoint_masks:
            if block < 0 or block & ~self.mask or block & used:
                raise ValueError('the supplied column sets must be disjoint and involved')
            if len(reduce_equations([(row & block, 0) for row, _ in self.basis])) != self.rank:
                raise ValueError('each supplied column set must span the check space')
            used |= block
            count += 1
        return max(1, count)


def fourier_budget(system, eta, epsilon, packing=None):
    """Bound the discarded character mass and the number of distinct retained characters."""
    rank = system.rank
    if packing is None:
        rates = [eta**len(bank) for bank in system.banks]
        lower_factor, rate, multiplicity = prod(1-x for x in rates), max(rates), 1
    else:
        lower_factor, rate, multiplicity = packing.lower, packing.rate, len(packing.blocks)
    tail_terms = [comb(rank, j)*rate**j for j in range(rank+1)]
    height = rank
    tail = F(0)
    while height > 0 and tail+tail_terms[height] <= epsilon*lower_factor/64:
        tail += tail_terms[height]
        height -= 1
    count = min(1 << rank, 1+multiplicity*sum(comb(rank, j) for j in range(1, height+1)))
    return height, tail, count, lower_factor


def fourier_interval(system, eta, epsilon, pin_interval, packing=None):
    """Recover the affine mass using only relative intervals on positive local pin patterns."""
    if not system.consistent:
        return F(0), F(0)
    if not system.rank:
        return pin_interval(0, 0, epsilon)
    height, tail, count, lower_factor = fourier_budget(system, eta, epsilon, packing)
    if packing is None:
        words = (sum(1 << j for j in subset) for size in range(1, height+1)
                 for subset in combinations(range(system.rank), size))
    else:
        words = packing.light_words(height)
    return retained_character_interval(system, eta, epsilon, pin_interval,
                                       words, tail, count, lower_factor)


def retained_character_interval(system, eta, epsilon, pin_interval, words, tail, count, lower_factor):
    """Use distinct nonzero retained characters and upper bounds on mass omitted and count."""
    rank = system.rank
    accuracy = epsilon*lower_factor/(64*count)
    base_lo, base_hi = pin_interval(0, 0, accuracy)
    lo, hi = base_lo-tail*base_hi, base_hi+tail*base_hi
    for dual in words:
        mask = sign = 0
        for j in sites(dual):
            row, rhs = system.basis[j]
            mask ^= row
            sign ^= rhs
        bias = eta**mask.bit_count()
        if bias <= accuracy:
            lo -= bias*base_hi
            hi += bias*base_hi
            continue
        indices = sites(mask)
        for bits in product(BITS, repeat=len(indices)):
            pattern = sum(b << j for b, j in zip(bits, indices))
            low, high = pin_interval(mask, pattern, accuracy)
            if parity(pattern) ^ sign:
                lo -= high
                hi -= low
            else:
                lo += low
                hi += high
    return max(lo, lower_factor*base_lo)/(1 << rank), min(base_hi, hi/(1 << rank))


def flagged_syndromes(system, means, eta, distance, rng):
    """One dual-vector proposal at a supplied exterior. None restarts the entire draw."""
    rank = system.rank
    nonzero_weight = ((1 << rank)-1)*eta**distance
    dual = rng.randrange(1, 1 << rank) if coin(nonzero_weight/(1+nonzero_weight), rng) else 0
    return complete_flagged_syndromes(system, means, dual, eta**distance if dual else F(1), rng)


def complete_flagged_syndromes(system, means, dual, envelope_weight, rng):
    """Thin one proposed dual word and draw the compatible fair bits at this exterior."""
    forced = {i for i, col in system.columns.items() if parity(dual & col)}
    if dual and not coin(prod(abs(means[i]) for i in forced)/envelope_weight, rng):
        return None
    fair = preferred = 0
    for i in system.support:
        if i not in forced and coin(1-abs(means[i]), rng):
            fair |= 1 << i
        elif means[i] < 0:
            preferred |= 1 << i
    basis = reduce_equations([(row & fair, rhs ^ parity(row & preferred)) for row, rhs in system.basis])
    if basis is None:
        return None
    pivots = sum(1 << (row.bit_length()-1) for row, _ in basis)
    word = rng.getrandbits(fair.bit_length()) & fair & ~pivots
    for row, rhs in basis:
        word |= (parity(word & row) ^ rhs) << (row.bit_length()-1)
    return preferred | word


class AffineParityPath:
    """Rows are binary masks on the edge list of the supplied ParityPath."""

    def __init__(self, local, rows):
        self.local = local
        stage = local.stage
        self.edges = tuple(stage.scopes[i] for i in range(len(stage.edge_groups)))
        fixed = {i: b for i, b in enumerate(stage.targets[:len(self.edges)]) if b is not None}
        self.system = AffineSystem(len(self.edges), rows, fixed)
        self.copies = len(stage.edge_groups[0])
        # At most nine control types change per output, even at fixed private gate bits.
        letters = max(sum(sorted(Counter(slot for _, slot in stage.base.positions[g]).values(),
                                 reverse=True)[:9]) for groups in stage.edge_groups for g in groups)
        # (342/341)^200 < 2. This dyadic upper bound avoids enormous numerator powers.
        envelope = 1 << ((letters+199)//200)
        self.eta = F(envelope-1, envelope+1)**self.copies

    @cached_property
    def basis_packing(self):
        return maximum_packing(self.system.columns, self.system.rank)

    @cached_property
    def packed_envelope(self):
        return BasisEnvelope(self.system.columns, self.system.rank, self.basis_packing.bases, self.eta)

    @cached_property
    def layered_envelope(self):
        from layered_column_bases_on_the_physical_xor_path import path_envelope
        return path_envelope(self)

    def stage_at(self, mask, word):
        if not mask:
            return self.local.stage
        extra = {self.edges[i]: (word >> i) & 1 for i in sites(mask)}
        return ParityStage(self.local.stage.source, self.local.stage.syndromes | extra, self.copies)

    def count_interval(self, epsilon, method='auto', disjoint_bases=(), *, internal=None):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError('relative accuracy must be in (0,1]')
        if internal is not None and method != 'layered':
            raise ValueError('an internal column set requires the layered method')
        system = self.system
        if not system.consistent:
            return F(0), F(0)
        if method == 'auto':
            method = 'enumerate'
            if system.rank and system.nullity:
                costs = {'enumerate': 1 << system.nullity}
                for name, packing in (('fourier', None), ('packing', self.packed_envelope)):
                    _, _, count, lower = fourier_budget(system, self.eta, epsilon, packing)
                    costs[name] = F(count, lower)
                if min(costs.values()) > 2 and all(self.layered_envelope.ranks):
                    from layered_column_bases_on_the_physical_xor_path import layered_fourier_budget
                    _, _, count, lower = layered_fourier_budget(self.layered_envelope, epsilon)
                    costs['layered'] = F(count, lower)
                method = min(costs, key=costs.get)
        if method == 'layered':
            from layered_column_bases_on_the_physical_xor_path import layered_count_interval
            return layered_count_interval(self, internal, epsilon)
        if method == 'distance':
            distance = system.distance_from_bases(disjoint_bases)
            error = ((1 << system.rank)-1)*self.eta**distance
            if error <= epsilon/8:
                lo, hi = local_interval(self.local.stage, epsilon/8)
                return lo*(1-error)/(1 << system.rank), hi*(1+error)/(1 << system.rank)
            method = 'fourier'
        if method in ('fourier', 'packing'):
            packing = self.packed_envelope if system.rank and method == 'packing' else None
            return fourier_interval(system, self.eta, epsilon,
                                    lambda mask, bits, err: local_interval(self.stage_at(mask, bits), err), packing)
        if method != 'enumerate':
            raise ValueError('unknown counting method')
        lo = hi = 0
        for word in system.solutions():
            lower, upper = local_interval(self.stage_at(system.mask, word), epsilon)
            lo += lower
            hi += upper
        return lo, hi

    def observation_probability(self, epsilon, method='auto', disjoint_bases=(), *, internal=None):
        accuracy = F(epsilon)/4
        lo, hi = self.count_interval(accuracy, method, disjoint_bases, internal=internal)
        base_lo, base_hi = local_interval(self.local.stage, accuracy)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def atom_probability(self, parents, completion, epsilon, method='auto', disjoint_bases=(), *, internal=None):
        mass = self.local.stage.atom_weight(parents, completion)
        if not mass:
            return F(0), F(0)
        work = completion[1]
        word = sum((sum(work[g][0] for g in group) % 2) << i
                   for i, group in enumerate(self.local.stage.edge_groups))
        if not self.system.accepts(word):
            return F(0), F(0)
        lo, hi = self.count_interval(epsilon, method, disjoint_bases, internal=internal)
        return F(mass, hi), min(F(1), F(mass, lo))

    def _word(self, bits):
        names = self.local.body.work_ids
        return sum((sum(bits[names[g][0]] for g in group) % 2) << i
                   for i, group in enumerate(self.local.stage.edge_groups))

    def output_entries(self, indices, bits, colors):
        stage, body = self.local.stage, self.local.body
        parents = tuple(bits[v] for v in body.parent_ids)
        tau = tuple(bits[v] for v in body.selector_ids)
        step = stage.base.spacer+1
        entries = {}
        for i in indices:
            seq = []
            for g in stage.edge_groups[i]:
                ids = body.work_ids[g]
                gates = tuple(bits[v] for v in ids[1:])
                group = stage.parent_group(g, parents)
                c0, c1 = (group.controls(tau, (y, *gates)) for y in BITS)
                w0 = w1 = 1
                for j, slot in stage.base.positions[g]:
                    if c0[slot] != c1[slot]:
                        x, y = colors[j*step:j*step+2]
                        w0 *= A+int(x == c0[slot]*y)
                        w1 *= A+int(x == c1[slot]*y)
                seq.append((ids[0], F(w1, w0+w1)))
            entries[i] = seq
        return entries

    def _enumeration_sampler(self):
        stages = (self.stage_at(self.system.mask, word) for word in self.system.solutions())
        return disjoint_stage_sampler(self.local.body, stages)

    def prepare_sampler(self, method='auto', disjoint_bases=(), *, internal=None):
        system = self.system
        if internal is not None and method != 'layered':
            raise ValueError('an internal column set requires the layered method')
        if not system.consistent:
            raise ValueError('the affine observation is inconsistent')
        if not system.rank:
            if method == 'layered' and internal is not None:
                from layered_column_bases_on_the_physical_xor_path import path_envelope
                path_envelope(self, internal)
            return self.local.prepare_sampler()
        rates = [self.eta**len(bank) for bank in system.banks]
        if method == 'auto':
            pivot_cost = prod((1+x)/(1-x) for x in rates)
            costs = {'pivots': pivot_cost, 'enumerate': 1 << system.nullity}
            if system.nullity:
                costs['packing'] = self.packed_envelope.normalizer/self.packed_envelope.lower
            if min(costs.values()) > 2 and all(self.layered_envelope.ranks):
                costs['layered'] = self.layered_envelope.normalizer/self.layered_envelope.lower
            method = min(costs, key=costs.get)
        if method == 'enumerate':
            choose = self._enumeration_sampler()
            return lambda rng=None: choose(SystemRandom() if rng is None else rng)
        if method not in ('pivots', 'distance', 'packing', 'layered', 'reject'):
            raise ValueError('unknown sampling method')
        if method == 'packing':
            envelope = self.packed_envelope
        if method == 'layered':
            from layered_column_bases_on_the_physical_xor_path import path_envelope
            envelope = self.layered_envelope if internal is None else path_envelope(self, internal)
        distance = system.distance_from_bases(disjoint_bases) if method == 'distance' else 1
        base_draw = self.local.prepare_sampler()
        bank_mask = sum(1 << i for bank in system.banks for i in bank)

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                bits, colors = base_draw(rng)
                word = self._word(bits)
                if method == 'reject':
                    if system.accepts(word):
                        return bits, colors
                    continue
                if method in ('distance', 'packing', 'layered'):
                    entries = self.output_entries(system.support, bits, colors)
                    means = {i: prod(1-2*p for _, p in seq) for i, seq in entries.items()}
                    if method != 'distance':
                        dual, weight = envelope.propose(rng)
                        chosen = complete_flagged_syndromes(system, means, dual, weight, rng)
                    else:
                        chosen = flagged_syndromes(system, means, self.eta, distance, rng)
                    if chosen is None:
                        continue
                    for i, seq in entries.items():
                        write_parity(bits, seq, (chosen >> i) & 1, rng)
                    return bits, colors
                entries = self.output_entries(sites(bank_mask), bits, colors)
                writes = []
                acceptance = F(1)
                for j, (row, rhs) in enumerate(system.basis):
                    target = rhs ^ parity(word & row & ~bank_mask)
                    seq = [entry for i in system.banks[j] for entry in entries[i]]
                    mean = prod(1-2*p for _, p in seq)
                    acceptance *= (1+(-1)**target*mean)/(1+rates[j])
                    writes.append((seq, target))
                if coin(acceptance, rng):
                    for seq, target in writes:
                        write_parity(bits, seq, target, rng)
                    return bits, colors
        return draw


def from_affine_clauses(clauses, spacer, demand_after, syndromes, equations, parent_pins=None, demand_step=None):
    """Each equation is (iterable of unordered printed parent pairs, right-hand bit)."""
    local = from_parity_clauses(clauses, spacer, demand_after, syndromes, parent_pins, demand_step)
    ids = local.body.parent_ids
    edge_index = {tuple(sorted(ids[v] for v in local.stage.scopes[i])): i
                  for i in range(len(local.stage.edge_groups))}
    rows = []
    for edges, rhs in equations:
        mask = 0
        for edge in edges:
            label = tuple(sorted(edge))
            if label not in edge_index:
                raise ValueError('an equation names an unknown physical path edge')
            mask ^= 1 << edge_index[label]
        rows.append((mask, rhs))
    return AffineParityPath(local, rows)
