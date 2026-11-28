"""A connected early prefix with an adverse crossing field in both switch strata."""

from decimal import Decimal, MAX_EMAX, MIN_EMIN, localcontext
from functools import cache
from itertools import product

from first_parity_at_an_interior_matching_prefix import padded_prefix, tail_inventory
from literal_guarded_quartet_transfer import add, chain, literal_path_blocks, matrix_power, mul
from literal_interior_matching_prefix import table_sum
from reading_one_affine_path_syndrome import syndrome_word


def particle_source(groups):
    """Return 6g distinct proper old clauses, with x, v, z, w in four consecutive banks."""
    if groups < 3:
        raise ValueError("the cycle needs at least three groups")
    def vertex(i):
        return groups+1+(i % groups)
    early = [(i+1, vertex(i), vertex(i+1)) for i in range(groups)]
    crossing = [(i+1, vertex(i+1), vertex(i+2)) for i in range(groups)]
    corners = [(-(i+1), sign*(2*groups+i+1), other*(3*groups+i+1))
               for i in range(groups) for sign, other in product((-1, 1), repeat=2)]
    return tuple(early+crossing+corners)


def early_matching_prefix(groups):
    """Keep the established three-quarter target and stop its first repetition early."""
    instance = padded_prefix(particle_source(groups))
    cut = len(instance.old)//32+2*groups
    return instance, cut


def prepare_corner_first_extension(groups):
    """Reorder the same source and extend any exposed prefix without changing its matched parities."""
    if groups < 8 or groups % 8:
        raise ValueError("the corner-first control uses a positive multiple of eight groups")
    rows = particle_source(groups)
    start = 2*groups
    ordered = rows[start:start+groups]+rows[:start]+rows[start+groups:]
    inst = padded_prefix(ordered)
    cut = len(inst.old)//32+2*groups
    required = {abs(lit) for row in inst.clauses[:cut] for lit in row}
    old = {abs(lit) for row in inst.old for lit in row}
    default = {name: int(groups < name <= 2*groups or name > 4*groups) for name in old}

    def extend(prefix):
        if prefix.keys() != required or any(value not in (0, 1) for value in prefix.values()):
            raise ValueError("supply exactly the decoded early switch, old variables and helpers")
        word = default | prefix
        for j in range(groups, len(inst.old)):
            first = inst.old[j][0]
            first_false = word[abs(first)] == (first < 0)
            word[inst.switch+j+1] = int(word[inst.switch] and first_false)
        return word

    return inst, cut, extend


def recombine_seen_values(particles, groups):
    """Build the explicit witness when every required old bit occurred in the supplied particles.

    Particles are pairs of g-bit integers for the earlier x and v banks.
    """
    full = (1 << groups)-1
    seen_zero = seen_one = 0
    for x, v in particles:
        if min(x, v) < 0 or max(x, v) > full:
            raise ValueError("a particle bank falls outside the source")
        seen_zero |= full ^ x
        seen_one |= v
    if seen_zero == seen_one == full:
        return full << groups
    return None


def native_ancestor_histogram(groups, rounding):
    """Directed sums for H zeros in the exposed x bank on a literal grouped 24-copy path.

    The control fixes path parents at zero, sums the common selector, and keeps
    the native color matrices. One forced x and v tail rail follows each cell.
    """
    inst, cut = early_matching_prefix(groups)
    k, repeat, copies, spacer = 42*len(inst.clauses), 180000, 24, 4
    tail = tail_inventory(inst.clauses, cut)
    assert set(tail.crossing) == {-inst.switch} | set(range(1, 2*groups+1))
    histograms = {}
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin, ctx.rounding = 90, MAX_EMAX, MIN_EMIN, rounding
        for closed, phase in product((False, True), (0, 1)):
            parity, ending = literal_path_blocks(k, copies, repeat, spacer, phase, closed)
            six = [matrix_power(m, 6) for m in parity]

            @cache
            def clause(bits):
                code = syndrome_word([(1, 2, 3)], bits)
                return chain([six[(code >> j) & 1] for j in range(7)])

            # Each unmatched table occupies its own consecutive group of parity gadgets.
            counts = ((7*tail.triples, ((0, 0, 0), (1, 1, 1))),
                      (4*tail.triples, ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))),
                      (tail.agreements, ((0, 0), (1, 1))),
                      (tail.oppositions, ((0, 1), (1, 0))),
                      (tail.unused, ((0,), (1,))))
            common = chain([matrix_power(table_sum(parity, words), count) for count, words in counts])
            for y in (0, 1):
                calibrations = matrix_power(clause(7*y), len(inst.old)//32)
                last = chain([common, parity[y], ending])
                cells = {}
                for v, following, x in product((0, 1), repeat=3):
                    choices = [mul(clause((1-y)+2*x+4*h), clause((1-h)+2*v+4*following))
                               for h in (0, 1)]
                    cells[v, following, x] = chain([add(*choices), parity[1-x], parity[1-v]])
                result = [Decimal(0)]*(groups+1)
                for start in (0, 1):
                    states = {(start, 0): calibrations}
                    for _ in range(groups):
                        updated = {}
                        for (v, zeros), matrix in states.items():
                            for following, x in product((0, 1), repeat=2):
                                key = following, zeros+1-x
                                term = mul(matrix, cells[v, following, x])
                                updated[key] = add(updated[key], term) if key in updated else term
                        states = updated
                    for zeros in range(groups+1):
                        ring = mul(states[start, zeros], last)
                        result[zeros] += sum(ring[i][i] for i in range(len(ring)))
                histograms[closed, phase, y] = result
    return histograms, k, (21*copies*k+k+2)*repeat+1
