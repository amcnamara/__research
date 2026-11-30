"""Find a paid column whose deletion splits the signed odd problem into affordable parts."""

from dataclasses import dataclass

from networkx.utils import UnionFind

from excluded_normal_minors import dual_columns
from graphic_row_syndromes_on_signed_pivot_clauses import indices
from marked_cographic_syndromes_on_antipodal_horn_regions import paid_orientation_word, priced_nomination_word
from optimizing_whole_star_failures_on_linear_interfaces import minimum_bad_blocks
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns


def affine_terms(columns, target):
    """Express each change bit as an affine character of the odd solution space."""
    standard, _ = standard_columns(list(columns)+[target])
    if standard[-1].bit_length() > max(standard[:-1], default=0).bit_length():
        return None
    units = {}
    for i,col in enumerate(standard[:-1]):
        if col.bit_count() == 1:
            units.setdefault(col, i)
    particular = {units[1 << j] for j in indices(standard[-1])}
    return [((col, int(i in particular)),) for i,col in enumerate(dual_columns(columns))]


def affine_minimum(columns, target, weights, width):
    blocks = affine_terms(columns, target)
    if blocks is None:
        return None
    result = minimum_bad_blocks(blocks, width_cap=width, weights=weights)
    if result.bad is None:
        return None
    selected = [i for i,((form, sign),) in enumerate(blocks)
                if (form & result.exterior).bit_count() % 2 != sign]
    return result.bad, selected


def direct_parts(standard):
    components = UnionFind(range(len(standard)))
    at_row = {}
    for i, col in enumerate(standard):
        for k in indices(col):
            if k in at_row:
                components.union(i, at_row[k])
            else:
                at_row[k] = i
    result = []
    for members in components.to_sets():
        mask = 0
        for i in members:
            mask |= standard[i]
        result.append((sorted(members), mask))
    return sorted(result)


@dataclass
class Split:
    hub: int | None
    other: list
    columns: list
    hub_column: int
    target: int
    parts: list
    width_bound: int


def deletion_split(columns, hub):
    other = [i for i in range(len(columns)-1) if i != hub]
    extra = 0 if hub is None else columns[hub]
    standard, _ = standard_columns([columns[i] for i in other]+[extra,columns[-1]])
    parts = direct_parts(standard[:-2])
    bound = max((min(mask.bit_count(),len(group)-mask.bit_count()) for group,mask in parts), default=0)
    return Split(hub, other, standard[:-2], standard[-2], standard[-1], parts, bound)


def select_split(columns):
    best = deletion_split(columns, None)
    for i in range(len(columns)-1):
        trial = deletion_split(columns, i)
        if trial.width_bound < best.width_bound:
            best = trial
    return best


def conditional_supports(split, weights, width):
    if split.width_bound > width:
        return []
    rank = max(split.columns, default=0).bit_length()
    solutions = []
    for bit in range(1 if split.hub is None else 2):
        target = split.target ^ (split.hub_column if bit else 0)
        if target.bit_length() > rank:
            solutions.append(None)
            continue
        chosen = [split.hub] if bit else []
        for group, mask in split.parts:
            names = [split.other[i] for i in group]
            result = affine_minimum([split.columns[i] for i in group], target & mask,
                                    [weights[i] for i in names], width)
            if result is None:
                raise ArithmeticError("an affordable direct summand lost its feasible projection")
            chosen.extend(names[i] for i in result[1])
        cost = sum(weights[i] for i in chosen)
        solutions.append((cost, chosen))
    return solutions


def common_orientation_support(columns, weights, width=None):
    if width is None:
        width = max(1, len(weights).bit_length())
    solutions = [s for s in conditional_supports(select_split(columns), weights, width) if s is not None]
    return min(solutions, key=lambda s: s[0])[1] if solutions else None


def common_orientation_word(price, width=None):
    return paid_orientation_word(price, lambda a,w: common_orientation_support(a, w, width))


def common_nomination_word(tables, *, rows=None, width=None):
    return priced_nomination_word(tables, rows, lambda p: common_orientation_word(p, width))
