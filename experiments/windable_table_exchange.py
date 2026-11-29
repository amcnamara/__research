"""Rational binary-noise paths connecting positive windable tensors of the same arity."""

from fractions import Fraction as F
from itertools import combinations, product

from paired_winding_at_native_junctions import as_index, windable
from thermal_fano_exterior_sampling import ceil_log2
from winding_at_signed_five_row_junctions import BITS


def fewest_interior_pins(path, pins):
    """Factor a failed contraction into the fewest internal-bit sectors for this evidence."""
    free = tuple(v for v in path.internal if v not in pins)
    if path.windable():
        return (), {(): (path.external, path.table)}
    exterior_terms = {}
    for x in path.table:
        word = pins | dict(zip(path.external, x))
        exterior_terms[x] = path.terms[as_index(word[v] for v in path.boundary)]
    interiors = tuple(product(BITS, repeat=2))
    for size in range(1, len(free)+1):
        for chosen in combinations(free, size):
            positions = [path.internal.index(v) for v in chosen]
            options = {}
            for setting in product(BITS, repeat=size):
                include = [j for j, full in enumerate(interiors) if tuple(full[i] for i in positions) == setting]
                table = {x: F(sum(terms[j] for j in include)) for x, terms in exterior_terms.items()}
                if size < len(free):
                    # One hidden pin splits the path into a binary and a far-side
                    # factor. Fixing the binary's coordinates leaves the latter
                    # times a common positive scalar.
                    far = path.boundary[2:] if positions[0] == 0 else path.boundary[:3]
                    near = [i for i,v in enumerate(path.external) if v not in far]
                    sliced = tuple(int(w) for x,w in table.items() if not any(x[i] for i in near))
                    if not windable(sliced):
                        break
                options[setting] = (path.external, table)
            else:
                return chosen, options
    raise AssertionError("two fixed interiors must split into binary, unary and binary tables")


def noise_plan(table):
    """Keep the base and bit-swapped table before erasing each successive coordinate."""
    stages = []
    current = table
    for coordinate in range(len(next(iter(table)))):
        flipped = {x: current[x[:coordinate] + (1-x[coordinate],) + x[coordinate+1:]] for x in current}
        levels = max(ceil_log2(F(flipped[x], w)) for x,w in current.items())
        if levels:
            stages.append((current, flipped, levels))
            current = {x: F(w+flipped[x], 2) for x,w in current.items()}
    return stages, current


def noise_endpoint(base, flipped, levels, index):
    if not index:
        return base
    denominator = 1 << (levels+1-index)
    return {x: F((denominator-1)*w+flipped[x],denominator) for x,w in base.items()}


def noise_intervals(stages, erase):
    for base, flipped, levels in (stages if erase else reversed(stages)):
        indices = range(levels) if erase else range(levels-1,-1,-1)
        for j in indices:
            yield (noise_endpoint(base, flipped, levels, j+int(not erase)),
                   noise_endpoint(base, flipped, levels, j+int(erase)))


def windable_exchange_steps(start, finish, reverse=False):
    """Yield each actual sector bridge before its move and its local two-table ratio."""
    plans = []
    levels = 0
    for (scope, a), (other, b) in zip(start, finish, strict=True):
        if scope != other or a.keys() != b.keys():
            raise ValueError("sector tables must have common coordinates")
        left, right = noise_plan(a), noise_plan(b)
        plans.append((scope, left, right))
        levels += sum(n for stages, _ in (left, right) for _, _, n in stages)
    steps = 16*levels
    current = list(finish if reverse else start)
    indices = range(len(plans)-1,-1,-1) if reverse else range(len(plans))
    for i in indices:
        scope, left, right = plans[i]
        first, second = (right, left) if reverse else (left, right)
        for plan, erase in ((first, True), (second, False)):
            if not erase:
                old = next(iter(first[1].values()))
                new = next(iter(second[1].values()))
                if old != new:
                    yield tuple(current), (), {():old}, {():new}
                current[i] = (scope, second[1])
            for initial, final in noise_intervals(plan[0], erase):
                previous = initial
                for j in range(1, steps+1):
                    following = {x:F((steps-j)*w+j*final[x],steps) for x,w in initial.items()}
                    yield tuple(current), scope, previous, following
                    current[i] = (scope, following)
                    previous = following
