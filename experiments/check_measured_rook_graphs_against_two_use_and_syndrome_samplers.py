"""Compare two newer measured sources on signed logical joins of the rook-board family."""

from collections import defaultdict
from functools import reduce
from math import factorial
from operator import or_, xor
from random import Random
from types import SimpleNamespace

from check_shared_matching_ports_on_the_numbered_sat_prism import arguments, board, reject
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from perfect_matchings_in_received_exact_one_prism_ports import port_tables
from random_column_bases_on_affine_sat import columns_of
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreTrellis, block_profile, kernel_order
from signed_prism_ports_as_general_perfect_matchings import GeneralShore, exact_count


def position_directions(law, old, logical):
    """Extract each toggle separately from actual local tuples, even at shared service vertices."""
    N = law.n+12*len(law.ends)
    fiber = SimpleNamespace(columns=columns_of([(m, h) for _, m, h in logical], N),
                            target=sum(h << i for i, (_, _, h) in enumerate(logical)))
    size, tables = port_tables(law, old, logical)
    supports = [dict() for _ in range(size)]
    directions = []
    for j, table in enumerate(tables):
        offset = law.n+12*j
        labels = {key: {assignment_syndrome(fiber.columns[offset:offset+12], w) for w in words}
                  for key, words in table.words.items()}
        assert all(len(s) == 1 for s in labels.values())
        values = {k: next(iter(s)) for k, s in labels.items()}
        base = next(iter(values.values()))
        directions.append(tuple(sorted({v ^ base for v in values.values()} - {0})))
        for i, root in enumerate(table.roots):
            delta, = {v ^ u for choice, v in values.items() for other, u in values.items()
                      if choice[:i]+(choice[i]^1,)+choice[i+1:] == other}
            assert delta
            supports[root][j] = delta
    used = 0
    for col in supports:
        assert not reduce(xor, col.values())
        touched = reduce(or_, col.values())
        assert not (used & touched) and touched.bit_count() == len(col)-1
        used |= touched
    return fiber, directions, supports


def boundaries(directions, supports, order):
    """Check every whole-edge cut against the count of split source trees."""
    widths, _, _ = block_profile(directions, order)
    index = {j: k for k, j in enumerate(order)}
    intervals = [(min(index[j] for j in col), max(index[j] for j in col)) for col in supports]
    entries = [0]*(len(order)+1)
    for begin, end in intervals:
        entries[begin+1] += 1
        entries[end+1] -= 1
    for j in range(1, len(entries)):
        entries[j] += entries[j-1]
    assert entries == widths
    cut = 1+sorted(end for _, end in intervals)[(len(supports)-1)//4]
    toggles = [reduce(xor, (v for j, v in col.items() if index[j] < cut), 0) for col in supports]
    assert sum(map(bool, toggles)) == widths[cut]
    assert 2*widths[cut] >= len(supports)-4
    return widths[cut], len(widths)


def full_prefixes(n, supports, directions):
    # A sum of the mixed toggles identifies the selected subset of mixed positions.
    # Distinct pair choices that share a service cannot both be made.
    services = defaultdict(list)
    for r, col in enumerate(supports):
        for j in col:
            services[j].append(r)
    conflicts = [0]*len(supports)
    for ends in services.values():
        if len(ends) == 2:
            u, v = ends
            conflicts[u] |= 1 << v
            conflicts[v] |= 1 << u
    assert all(row.bit_count() == 2*(n-1) for row in conflicts)
    order = list(range(len(directions)))
    Random(711+n).shuffle(order)
    index = {j: k for k, j in enumerate(order)}
    cut = 1+sorted(max(index[j] for j in col) for col in supports)[(n*n-1)//4]
    toggles = [reduce(xor, (v for j, v in col.items() if index[j] < cut), 0) for col in supports]
    mixed = sum(1 << i for i, v in enumerate(toggles) if v)
    assert 2*mixed.bit_count() >= n*n-4
    states = {0}

    def visit(available, state):
        count = 1
        while available:
            p = available & -available
            available ^= p
            i = p.bit_length()-1
            child = state ^ toggles[i]
            assert child not in states
            states.add(child)
            count += visit(available & ~conflicts[i], child)
        return count

    assert visit(mixed, 0) == len(states)
    k = n//8
    assert len(states)*factorial(k) >= (n*n//4)**k
    return len(states)


if __name__ == "__main__":
    for sign in (0, 1):
        recovered = GeneralShore(*arguments(board(2, tilt=sign)))
        assert len(recovered.graph) == 72 and recovered.mass(exact_count) == 298161
    print("two-use finite ties", 2, 298161, flush=True)
    checked = 0
    for r in range(3, 9):
        job = board(r)
        args = arguments(job)
        reject("more than two nonunary", GeneralShore, *args)
        law, old, logical = args
        fiber, directions, support = position_directions(*args)
        assert len(support) == r*r
        natural = tuple(range(len(directions)))
        grouped, _ = kernel_order(directions)
        rng = Random(r*509)
        samples = [natural, grouped]+[rng.sample(natural, len(natural)) for _ in range(5)]
        cuts = []
        for order in samples:
            width, n = boundaries(directions, support, order)
            checked += n
            cuts.append(width)
        live = full_prefixes(r, support, directions)
        limit = len(fiber.columns).bit_length()
        if r >= 6:
            assert r*r > 2*limit+4
            reject("syndrome width", ShoreTrellis, law, old, fiber, limit)
        print("side, split counts at first quarter, limit, distinct completable states",
              r, cuts, limit, live, flush=True)
    print("verified ordered cuts", checked)
