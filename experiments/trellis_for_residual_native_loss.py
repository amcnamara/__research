"""Count and unrank verified native SAT words through the residual character interfaces."""

from collections import Counter
from fractions import Fraction

from affine_orbit_tests_for_native_pair_merges import coordinate_solver, insert
from affine_selector_fourier_groups import affine_space
from residual_loss_after_xor_extraction import walsh_eighths
from sampling_separable_native_loss import active_bits
from trellis_for_affine_path_evidence import SyndromeTrellis, checked_order, profile, row_connected_order


def character_checks(directions):
    """One parity check for each dependent column of the character generator."""
    pivots = {}
    independent = [i for i, a in enumerate(directions) if insert(pivots, a)]
    coordinates = coordinate_solver([directions[i] for i in independent])
    chosen = set(independent)
    checks = []
    for i, a in enumerate(directions):
        if i not in chosen:
            row = (1 << i) | sum(1 << independent[j] for j in active_bits(coordinates(a)))
            checks.append((row, 0))
    return checks, independent


def packet_chain_order(system, forms, directions, reverse=False):
    """Recognize a union of paths and cycles in the loss support of disjoint packet cells."""
    owner = {}
    seen_sites = set()
    cells = []
    for mask, _ in system.equations:
        sites = set(active_bits(mask))
        if len(sites) != 3 or seen_sites & sites:
            return None
        seen_sites.update(sites)
        cells.append(sites)
        for j in sites:
            for bit in active_bits(forms[system.variables[j]] >> 1):
                owner[bit] = len(cells)-1
    if len(seen_sites) != len(system.variables):
        return None
    edges = [set() for _ in cells]
    scopes = []
    for a in directions:
        group = tuple(sorted({owner[bit] for bit in active_bits(a)}))
        if len(group) > 2:
            return None
        if len(group) == 2:
            u, v = group
            edges[u].add(v)
            edges[v].add(u)
        scopes.append(group)
    if any(len(neighbors) > 2 for neighbors in edges):
        return None
    todo = set(range(len(cells)))
    starts = sorted(todo, key=lambda v: (len(edges[v]) == 2, v))
    groups = []
    for root in starts:
        if root not in todo:
            continue
        chain = [root]
        todo.remove(root)
        while adjacent := edges[chain[-1]] & todo:
            following = min(adjacent)
            chain.append(following)
            todo.remove(following)
        groups.append(chain[::-1] if reverse else chain)
    # A crossing term travels with its earlier cell, except the closing edge of each cycle.
    where = {}
    for c, chain in enumerate(groups):
        for j, v in enumerate(chain):
            where[v] = c, j
    def order_key(index):
        coords = [where[v] for v in scopes[index]]
        component, first = min(coords)
        last = max(coords)[1]
        if last-first > 1:
            first = last
        return component, first, len(coords), index
    return sorted(range(len(directions)), key=order_key)


class NativeLossTrellis:
    def __init__(self, system, order=None, width_limit=None):
        solution = system.coordinates()
        if solution is None:
            raise ValueError("inconsistent extracted parity equations")
        self.dimension, self.forms = solution
        spectrum = walsh_eighths(system.residual, self.forms)
        self.directions = tuple(sorted(a for a in spectrum if a))
        self.minimum_offset = spectrum.get(0, 0) - sum(abs(spectrum[a]) for a in self.directions)
        self.costs = [(2*max(0, spectrum[a]), 2*max(0, -spectrum[a])) for a in self.directions]
        length = len(self.directions)
        if order is None:
            candidates = [range(length), row_connected_order(self.directions)]
            for reverse in (False, True):
                chain = packet_chain_order(system, self.forms, self.directions, reverse)
                if chain is not None:
                    candidates.append(chain)
            order = min(candidates, key=lambda candidate: max(profile(self.directions, candidate)[0]))
        self.order = checked_order(order, length)
        self.widths = profile(self.directions, self.order)[0]
        if width_limit is not None and max(self.widths) > width_limit:
            raise ValueError(f"certified native character width {max(self.widths)} exceeds {width_limit}")
        checks, self.independent = character_checks(self.directions)
        self.nullity = self.dimension-len(self.independent)
        base = SyndromeTrellis(length, checks, Fraction(1, 2), order=self.order)
        assert base.widths == self.widths
        self.columns = base.columns
        self.suffix = [None]*length + [{0: {0: 1}}]
        for i in reversed(range(length)):
            j = self.order[i]
            layer = {}
            for state in base.backward[i]:
                counts = Counter()
                for bit, cost in enumerate(self.costs[j]):
                    after = state ^ (self.columns[j] if bit else 0)
                    for k, n in self.suffix[i+1].get(after, {}).items():
                        counts[k+cost] += n
                layer[state] = counts
            self.suffix[i] = layer
        self.by_loss = {}
        for offset, count in self.suffix[0][0].items():
            native = offset+self.minimum_offset
            assert native >= 0 and native % 8 == 0
            self.by_loss[native//8] = count << self.nullity

    def count_below(self, strict_cutoff):
        return sum(count for native, count in self.by_loss.items() if native < strict_cutoff)

    def unrank_below(self, strict_cutoff, index):
        if index < 0 or index >= self.count_below(strict_cutoff):
            raise ValueError("index is outside the verified old-word set")
        for native, count in sorted(self.by_loss.items()):
            if native >= strict_cutoff:
                break
            if index < count:
                break
            index -= count
        rank, free_seed = divmod(index, 1 << self.nullity)
        remaining = 8*native-self.minimum_offset
        state = bits = 0
        for i, j in enumerate(self.order):
            cost_zero, cost_one = self.costs[j]
            zero_count = self.suffix[i+1].get(state, {}).get(remaining-cost_zero, 0)
            if rank < zero_count:
                remaining -= cost_zero
            else:
                rank -= zero_count
                bits |= 1 << j
                state ^= self.columns[j]
                remaining -= cost_one
        assert state == remaining == rank == 0
        dim, coordinates = affine_space(self.dimension,
                                        [(self.directions[j], (bits >> j) & 1) for j in self.independent])
        assert dim == self.nullity
        def value(form, word):
            return (form & 1) ^ (((form >> 1) & word).bit_count() % 2)
        u = sum(value(f, free_seed) << i for i, f in enumerate(coordinates))
        return {v: value(f, u) for v, f in self.forms.items()}

    def draw_below(self, strict_cutoff, rng):
        count = self.count_below(strict_cutoff)
        if not count:
            raise ValueError("no old word satisfies the strict native threshold")
        return self.unrank_below(strict_cutoff, rng.randrange(count))
