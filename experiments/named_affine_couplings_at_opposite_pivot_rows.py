"""Recognize named four-site parity couplings and derandomize their exact pivot law."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import networkx as nx

from fourier_coordinates_of_the_summed_pivot_loss import bits, coordinates
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def uniform_section(rows, n):
    """Return affine forms of free fair bits for all coordinates, or None for an empty fiber."""
    pivots = {}
    for vector, rhs in rows:
        while vector:
            lead = vector.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = vector, rhs
                break
            row, sign = pivots[lead]
            vector ^= row
            rhs ^= sign
        if not vector and rhs:
            return None
    forms = []
    free = 0
    for i in range(n):
        if i not in pivots:
            forms.append((1 << free, 0))
            free += 1
        else:
            row, rhs = pivots[i]
            mask = 0
            for j in bits(row ^ (1 << i)):
                earlier, sign = forms[j]
                mask ^= earlier
                rhs ^= sign
            forms.append((mask, rhs))
    return forms, free


def transport(model, c, d):
    """Check full matching of pivot supports, signed offsets and both uniform marginals."""
    left = sorted(model.by_component[c], key=lambda row: abs(row[0]))
    right = sorted(model.by_component[d], key=lambda row: abs(row[0]))
    if len(left) != len(right) or len(left) != len({abs(p) for p, _, _ in left}):
        return None
    if any(l[0] != -r[0] for l, r in zip(left, right)):
        return None
    first = model.sites[c]
    names = first + model.sites[d]
    positions = {v: 1 << i for i, v in enumerate(names)}
    equations = []
    for (_, a, b), (_, u, v) in zip(left, right):
        row = positions[abs(a)] ^ positions[abs(b)] ^ positions[abs(u)] ^ positions[abs(v)]
        rhs = 1 ^ (a < 0) ^ (b < 0) ^ (u < 0) ^ (v < 0)
        equations.append((row, rhs))
    section = uniform_section(equations, len(names))
    if section is None:
        return None
    forms, free = section
    for part in (forms[:len(first)], forms[len(first):]):
        basis, _ = coordinates([row for row, _ in part])
        if len(basis) != len(part):
            return None
    return dict(zip(names, forms)), free


def matching_sections(model):
    """Within each complete pivot scope, maximum cardinality maximizes coverage at every pivot."""
    scopes = defaultdict(list)
    for c, rows in model.by_component.items():
        scope = tuple(sorted(abs(row[0]) for row in rows))
        if len(scope) == len(set(scope)):
            scopes[scope].append(c)
    selected = []
    for members in scopes.values():
        graph, sections = nx.Graph(), {}
        for c, d in combinations(sorted(members), 2):
            section = transport(model, c, d)
            if section is not None:
                graph.add_edge(c, d)
                sections[c, d] = section
        for c, d in sorted(tuple(sorted(e)) for e in nx.max_weight_matching(graph, maxcardinality=True)):
            selected.append((c, d, sections[c, d]))
    return selected


@lru_cache(maxsize=32768)
def expected_star(parts):
    """Each tuple gives 16 times the negative/positive step probabilities and mean total demand."""
    distribution = [1]
    for minus, plus, _ in parts:
        zero = 16 - minus - plus
        following = [0] * (len(distribution) + 2)
        for j, score in enumerate(distribution):
            if score:
                following[j] += minus * score
                following[j + 1] += zero * score
                following[j + 2] += plus * score
        distribution = following
    n = len(parts)
    absolute = sum(abs(i - n) * a for i, a in enumerate(distribution))
    total = Fraction(sum(part[2] for part in parts), 16)
    return (total - Fraction(absolute, 16**n)) / 2


def fair_star_price(k, half=15):
    if k < 0 or k > half:
        raise ValueError("the coupled-pair count must lie between zero and the half degree")
    parts = [(4, 4, 8)] * k + [(0, 4, 4)] * (half - k) + [(4, 0, 4)] * (half - k)
    return expected_star(tuple(sorted(parts))) / (2 * half)


@lru_cache(maxsize=16384)
def four_bit_price(reps, offset):
    rank = max((row.bit_length() for row in reps), default=0)
    minus = plus = total = 0
    weight = 16 >> rank
    for word in range(1 << rank):
        truth = offset
        for j, row in enumerate(reps):
            truth ^= ((row & word).bit_count() & 1) << j
        positive = (truth & 3) == 0
        negative = (truth >> 2) == 0
        plus += weight * int(positive and not negative)
        minus += weight * int(negative and not positive)
        total += weight * (int(positive) + int(negative))
    return minus, plus, total


class NamedPairLaw:
    def __init__(self, clauses, half=15):
        self.model = model = ExteriorComponents(clauses, half)
        sections = matching_sections(model)
        self.pairs = [(c, d) for c, d, _ in sections]
        self.forms, self.dimension, self.parts = {}, {}, defaultdict(list)
        self.coverage = dict.fromkeys(model.pivots, 0)
        taken = set()
        for c, d, (forms, free) in sections:
            g = c
            self.dimension[g] = free
            self.forms.update((v, (g, mask, sign)) for v, (mask, sign) in forms.items())
            taken.update((c, d))
            second = {abs(row[0]): row for row in model.by_component[d]}
            for row in model.by_component[c]:
                p = abs(row[0])
                positive, negative = sorted((row, second[p]), reverse=True)
                self.parts[p].append((g, 0, self._literals(positive[1:] + negative[1:])))
                self.coverage[p] += 1
        for c, sites in model.sites.items():
            if c in taken:
                continue
            self.dimension[c] = len(sites)
            self.forms.update((v, (c, 1 << i, 0)) for i, v in enumerate(sites))
            for p, a, b in model.by_component[c]:
                self.parts[abs(p)].append((c, 1 if p > 0 else -1, self._literals((a, b))))
        self.influence = defaultdict(set)
        for p, parts in self.parts.items():
            for g, _, literals in parts:
                masks = 0
                for mask, _ in literals:
                    masks |= mask
                for bit in bits(masks):
                    self.influence[g, bit].add(p)

    def _literals(self, literals):
        return tuple((self.forms[abs(v)][1], self.forms[abs(v)][2] ^ (v < 0)) for v in literals)

    def price(self, p, known, values):
        parts = []
        for g, sign, literals in self.parts[p]:
            fixed, draw = known.get(g, 0), values.get(g, 0)
            if sign:
                # These sites are distinct independent coordinates of an unpaired component.
                amount = 16
                for mask, complement in literals:
                    if not mask & fixed:
                        amount //= 2
                    elif bool(mask & draw) ^ complement:
                        amount = 0
                parts.append((0, amount, amount) if sign > 0 else (amount, 0, amount))
            else:
                masks = [mask & ~fixed for mask, _ in literals]
                offset = sum((c ^ ((mask & draw).bit_count() & 1)) << j
                             for j, (mask, c) in enumerate(literals))
                _, representations = coordinates(masks)
                parts.append(four_bit_price(tuple(representations[mask] for mask in masks), offset))
        return expected_star(tuple(sorted(parts)))

    def starting_loss(self):
        return sum(2 * self.model.half * fair_star_price(k, self.model.half)
                   for k in self.coverage.values())

    def word(self, rng=None):
        """Take an exact draw if an RNG is supplied; otherwise derandomize every named free bit."""
        values = {}
        if rng is None:
            known = {}
            prior = {p: 2 * self.model.half * fair_star_price(k, self.model.half)
                     for p, k in self.coverage.items()}
            for g, dimension in self.dimension.items():
                known[g] = values[g] = 0
                for j in range(dimension):
                    touch = self.influence[g, j]
                    before = sum(prior[p] for p in touch)
                    known[g] |= 1 << j
                    zero = {p: self.price(p, known, values) for p in touch}
                    if sum(zero.values()) <= before:
                        prior.update(zero)
                    else:
                        values[g] |= 1 << j
                        prior.update({p: 2 * prior[p] - val for p, val in zero.items()})
        else:
            values = {g: rng.getrandbits(dimension) for g, dimension in self.dimension.items()}
        exterior = {v: offset ^ ((mask & values[g]).bit_count() & 1)
                    for v, (g, mask, offset) in self.forms.items()}
        out = optimal_word(self.model.rows, exterior)
        loss = sum(all(out[abs(v)] == (v < 0) for v in row) for row in self.model.rows)
        if rng is None and (loss != sum(prior.values()) or loss > self.starting_loss()):
            raise ArithmeticError("the named assignment disagrees with its conditional loss")
        return loss, out


def paired_physical_word(printed, rng=None):
    printed = tuple(tuple(r) for r in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    law = NamedPairLaw(rows)
    loss, raw = law.word(rng)
    return loss, _physical_word(printed, rows, decorated, mapping, raw, loss), law
