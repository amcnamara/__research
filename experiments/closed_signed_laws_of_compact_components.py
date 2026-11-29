"""Compute a named affine marginal using all components forced into the shared-pivot closure."""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, comb, isqrt

from affine_overlap_cuts import basis
from semantic_walsh_rank import parity, solve_equations
from separated_banks_at_balanced_stars import BankPlacement, PlacementBounds, certified_scales
from whole_component_pivot_laws import model_from_rows, phase


def component_scales(row_count_bits, half, site_degree, component_edges, component_sites, tau, power=None):
    """A fixed power retains ordinary log-log girth; the varying choice uses two square-root scales."""
    if power is not None and power < 1:
        raise ValueError("a positive fixed girth exponent is needed")
    if power is None:
        root = isqrt(row_count_bits.bit_length())
        power = max(1, root//64)
        copy_root = row_count_bits.bit_length()
        minimum = 1 << root
    else:
        copy_root = 64*(power+1)
        minimum = 1
    R, q, M, _, bounds = certified_scales(
        row_count_bits, half, site_degree, component_edges, tau, copy_root=copy_root, minimum_copies=minimum)
    B = 2+max(2*half, bounds.degree*component_sites*q)
    distance = 4*power
    banks = max(R, ceil(16*comb(2*half, 2)*B**(distance+1)/Fraction(tau)))
    count = (M//(R*q))*banks*q
    return banks, q, count, count-ceil(Fraction(tau)*count), PlacementBounds(bounds.degree, bounds.distance, distance)


def place_for_component_moments(rows, half=15, tau=Fraction(1, 32768), power=None):
    """Exact table search with both distances enforced, on the correspondingly scaled compact source."""
    model = model_from_rows(rows, half)
    degrees = Counter(abs(v) for _, a, b in model.rows for v in (a, b))
    banks, copies, count, keep, bounds = component_scales(
        len(model.rows).bit_length(), half, max(degrees.values()), max(map(len, model.by_component.values())),
        max(map(len, model.sites.values())), tau, power)
    layout = BankPlacement(model, banks, copies)
    for p in sorted(layout.stars):
        layout.find(p, count, keep, bounds, 4*half*tau)
    return layout, layout.connected_rows()


def shared_incidents(model, components):
    counts = Counter(p for c in components for p in model.interaction[c])
    return sum(v for v in counts.values() if v >= 2)


def scope_names(model, components):
    return tuple(sorted({abs(v) for c in components for row in model.by_component[c] for v in row}))


def component_closure(model, components, exterior_girth):
    if exterior_girth < 1:
        raise ValueError("a positive integer exterior girth bound is needed")
    closed = set(components)
    if any(c not in model.sites for c in closed):
        raise ValueError("unknown exterior component")
    queue = deque(sorted(closed))
    known, counts = set(), Counter()
    while queue:
        c = queue.popleft()
        for p in model.interaction[c]:
            if p in known:
                continue
            known.add(p)
            for d in model.interaction[p]:
                if d not in closed:
                    counts[d] += 1
                    if 2*counts[d] >= exterior_girth:
                        closed.add(d)
                        queue.append(d)
    return frozenset(closed)


@dataclass(frozen=True)
class AffineWordLaw:
    names: tuple
    origin: int
    moves: tuple

    def character(self, names):
        selected = set(names)
        if not selected.issubset(self.names):
            raise ValueError("the requested character is outside the selected scopes")
        mask = sum(1 << i for i, v in enumerate(self.names) if v in selected)
        if any(parity(mask & change) for change in self.moves):
            return 0
        return (-1)**parity(mask & self.origin)

    def restrict(self, names):
        names = tuple(sorted(set(names)))
        position = {v: i for i, v in enumerate(self.names)}
        keep = [position[v] for v in names]
        def project(word):
            return sum(((word >> source) & 1) << dest for dest, source in enumerate(keep))
        return AffineWordLaw(names, project(self.origin), basis(project(change) for change in self.moves))

    def probability(self, assignment):
        if any(v not in (0, 1) for v in assignment.values()):
            raise ValueError("a raw site pin must be zero or one")
        part = self.restrict(assignment)
        residual = part.origin ^ sum(assignment[v] << i for i, v in enumerate(part.names))
        if len(basis((*part.moves, residual))) > len(part.moves):
            return Fraction(0)
        return Fraction(1, 1 << len(part.moves))

    def sample(self, rng):
        word = self.origin
        for change in self.moves:
            if rng.randrange(2):
                word ^= change
        return {v: (word >> i) & 1 for i, v in enumerate(self.names)}


def affine_word_law(model, components):
    components = frozenset(components)
    names = scope_names(model, components)
    where = {v: i for i, v in enumerate(names)}
    rows = [(sum(1 << where[abs(v)] for v in row), phase(row))
            for c in components for row in model.by_component[c]]
    answer = solve_equations(rows, len(names))
    if answer is None:
        raise ValueError("the selected whole-component odd equations are inconsistent")
    origin, free = answer
    return AffineWordLaw(names, origin, tuple(free))


def closed_word_law(model, components, exterior_girth):
    components = frozenset(components)
    closed = component_closure(model, components, exterior_girth)
    return affine_word_law(model, closed).restrict(scope_names(model, components))
