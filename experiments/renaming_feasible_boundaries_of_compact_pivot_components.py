"""Find a common Horn orientation of the received component relations and lift its named word."""

from dataclasses import dataclass
from itertools import combinations, product

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from joint_projection_clause_forest import horn_word, minimal_clauses
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import local_tables


def component_primes(rows, table, ceiling=0):
    """Each distinct-contact prime is a minimally over-budget set of activated edges."""
    literals = {abs(p): p for p, _, _ in rows}
    if len(literals) != len(rows):
        allowed = {bits for bits, cost in table.costs.items() if cost <= ceiling}
        return tuple(minimal_clauses(table.sites, allowed))
    signs = tuple(literals[p] for p in table.sites)
    primes = []
    for bits, cost in table.costs.items():
        if cost <= ceiling:
            continue
        active = [i for i, p in enumerate(signs) if bits[i] == (p < 0)]
        if all(table.costs[bits[:i] + (1-bits[i],) + bits[i+1:]] <= ceiling for i in active):
            primes.append(tuple(signs[i] for i in active))
    return tuple(primes)


@dataclass
class ProjectedHornWord:
    status: str
    primes: dict
    orientation: dict | None
    word: dict | None = None
    loss: int | None = None
    active_omitted: int = 0


def horn_component_word(clauses, bit_budget, *, ceilings=None, omit=(), half=15):
    model = ExteriorComponents(clauses, half)
    dropped = frozenset(omit)
    ceilings = {} if ceilings is None else dict(ceilings)
    if not (dropped | ceilings.keys()) <= model.sites.keys():
        raise ValueError("ceilings and omissions must use observed component names")
    if any(type(b) is not int or b < 0 for b in ceilings.values()):
        raise ValueError("each local ceiling must be a nonnegative integer")
    tables = local_tables(model, bit_budget)
    primes = {c: component_primes(model.by_component[c], f, ceilings.get(c, 0))
              for c, f in tables.items() if c not in dropped}
    clauses = [row for group in primes.values() for row in group]
    pairs = {pair for row in clauses for pair in combinations(row, 2)}
    flips = named_two_sat(model.pivots, sorted(pairs))
    if flips is None:
        return ProjectedHornWord("orientation conflict", primes, None)
    names = sorted(model.pivots)
    indices = {p: i for i, p in enumerate(names, 1)}
    renamed = [tuple(indices[abs(v)] * (1 if (v > 0) ^ flips[abs(v)] else -1)
                     for v in row) for row in clauses]
    least = horn_word(len(names), renamed)
    if least is None:
        return ProjectedHornWord("infeasible relations", primes, flips)
    pins = {p: b ^ flips[p] for p, b in zip(names, least)}
    cost, word = model.complete_pivots(pins, bit_budget)
    active = sum(pins[abs(p)] == (p < 0) for c in dropped for p, _, _ in model.by_component[c])
    if 4*cost > 4*sum(b for c, b in ceilings.items() if c not in dropped) + active:
        raise ArithmeticError("completion exceeded the certified projected loss")
    return ProjectedHornWord("word", primes, flips, word, cost, active)


def native_horn_word(printed, bit_budget, *, half=15):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    result = horn_component_word(source, bit_budget, half=half)
    full = (None if result.word is None else
            _physical_word(printed, source, decorated, mapping, result.word, result.loss))
    return result, full


@dataclass
class ComplementaryBoundaryMeet:
    exterior: tuple
    first: tuple
    second: tuple
    meet: tuple
    cost: int


def largest_complementary_meets(model, orientation, bit_budget):
    """Give two extendible boundaries and their worst complementary meet for each nonzero table."""
    if set(orientation) != model.pivots or any(bit not in (0, 1) for bit in orientation.values()):
        raise ValueError("one orientation bit is required for each received pivot")
    result = {}
    for c, f in local_tables(model, bit_budget).items():
        rows = sorted(model.by_component[c], key=lambda r: abs(r[0]))
        if len(rows) != len(f.sites):
            raise ValueError("complementary boundaries require distinct contact pivots")
        best = None
        for bits in product((0, 1), repeat=len(model.sites[c])):
            word = dict(zip(model.sites[c], bits))
            first, second, meet = [], [], []
            for p, a, b in rows:
                fa = word[abs(a)] == (a < 0)
                fb = word[abs(b)] == (b < 0)
                u = int((p < 0) ^ (fa and fb))
                v = int((p < 0) ^ (not fa and not fb))
                gauge = orientation[abs(p)]
                first.append(u)
                second.append(v)
                meet.append(gauge ^ ((u ^ gauge) & (v ^ gauge)))
            first, second, meet = tuple(first), tuple(second), tuple(meet)
            if f.costs[first] or f.costs[second]:
                raise ArithmeticError("a constructed exterior boundary was infeasible")
            cost = f.costs[meet]
            if best is None or cost > best.cost:
                best = ComplementaryBoundaryMeet(bits, first, second, meet, cost)
        result[c] = best
    return result
