"""Clause packings and the remaining unary factors after scheduled Boolean restrictions."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

from pinned_gate_sign_cnf import zero_pad_rows


def normalized_rows(sites, rows):
    result = []
    for row in rows:
        literals = set(row)
        if any(type(v) is not int or not 1 <= abs(v) <= sites for v in literals):
            raise ValueError("invalid literal")
        if all(-v not in literals for v in literals):
            result.append(tuple(sorted(literals, key=abs)))
    return tuple(result)


@dataclass
class Packing:
    width: int
    points: int
    rows: tuple
    degrees: Counter

    def saturated(self, size):
        cap = self.points**(self.width-size)
        return tuple(s for s, degree in self.degrees.items() if len(s) == size and degree == cap)

    def touched(self):
        return {s[0] for s in self.degrees if len(s) == 1}


def packed_rows(rows, width, points):
    """Greedily enforce degree K^(j-s) on each nonempty s-site subset of a j-row."""
    if width < 1 or points < 2:
        raise ValueError("invalid width or number of projective points")
    degrees = Counter()
    accepted = []
    for row in rows:
        if len(row) != width:
            continue
        scope = tuple(sorted(map(abs, row)))
        if len(set(scope)) != width:
            raise ValueError("simplify tautologies and repeated literals first")
        subsets = [s for size in range(1, width+1) for s in combinations(scope, size)]
        if any(degrees[s] == points**(width-len(s)) for s in subsets):
            continue
        degrees.update(subsets)
        accepted.append(row)
    return Packing(width, points, tuple(accepted), degrees)


def substitute(rows, chosen):
    """Pin signed literal values according to a Boolean assignment on the chosen names."""
    return tuple(tuple(v for v in row if abs(v) not in chosen) for row in rows
                 if not any(chosen[abs(v)] == (v > 0) for v in row if abs(v) in chosen))


@dataclass
class RestrictionTrace:
    fixed: dict
    residual: tuple
    selected_sites: set
    packings: dict
    fixed_before: dict


def graded_trace(sites, rows, points, word):
    """Follow one Boolean restriction branch, keeping every original signed clause."""
    if not 0 <= word < 1 << sites:
        raise ValueError("word does not fit the named sites")
    residual = normalized_rows(sites, rows)
    width = max(map(len, residual), default=0)
    scheduled = defaultdict(set)
    selected = set()
    fixed = {}
    packs = {}
    fixed_before = {}
    for j in range(width, 0, -1):
        new = {i: (word >> (i-1)) & 1 for i in scheduled[j] if i not in fixed}
        fixed.update(new)
        residual = substitute(residual, new)
        fixed_before[j] = frozenset(fixed)
        if j == 1:
            break
        pack = packed_rows(residual, j, points)
        packs[j] = pack
        selected.update(pack.touched())
        for size in range(1, j):
            for subset in pack.saturated(size):
                scheduled[j-size].update(subset)
    return RestrictionTrace(fixed, residual, selected, packs, fixed_before)


def unary_choices(trace, sites):
    """The allowed values on independent names outside all selected row scopes."""
    choices = {i: {0, 1} for i in range(1, sites+1) if i not in trace.selected_sites}
    for row in trace.residual:
        if len(row) == 1:
            v, = row
            if abs(v) in choices:
                choices[abs(v)].intersection_update({int(v > 0)})
        elif any(abs(v) in choices for v in row):
            raise ValueError("a remaining nonunary row touches an unselected name")
    return choices


def joined_path_blocks(width, lengths):
    """Print consecutive paths joined through fixed private bits; lengths count path bits."""
    if width not in (2, 3) or not lengths or min(lengths) < width:
        raise ValueError("each path must have at least its clause width in sites")
    rows = []
    blocks = []
    next_site = 1
    for size in lengths:
        path = tuple(range(next_site, next_site+size))
        for start in range(size-width+1):
            names = path[start:start+width]
            rows.append(tuple(-v for v in names))
            if width == 3:
                rows.append(names)
        next_site += size
        pads = ()
        if len(lengths) > 1:
            pads = tuple(range(next_site, next_site+width))
            next_site += width
            if width == 2:
                a, b = pads
                rows.extend(((a, -b), (-a, b), (-a, -b), (-a, path[0])))
            else:
                rows.extend(zero_pad_rows(pads))
                rows.append((-pads[1], path[0], pads[2]))
        blocks.append((path, pads))
    for (path, pads), (following, _) in zip(blocks, blocks[1:]):
        if width == 2:
            rows.append((-pads[1], following[0]))
        else:
            rows.append((path[-1], -pads[0], following[0]))
    return tuple(rows), tuple(blocks)


def support_example(width, sites, points):
    """Connected bounded-occurrence example with the requested exact named dimension."""
    if width not in (2, 3) or sites < width or points < 3:
        raise ValueError("invalid example dimensions")
    limit = points**width//1040
    if points < 256 or sites <= limit:
        return joined_path_blocks(width, (sites,))
    count = (sites+limit-1)//limit
    size, excess = divmod(sites, count)
    return joined_path_blocks(width, tuple(size+(i < excess)-width for i in range(count)))
