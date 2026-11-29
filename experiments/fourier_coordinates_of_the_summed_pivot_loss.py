"""Minimize the measured pivot loss in signed Walsh coordinates and lift a named word."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod

from networkx.utils import UnionFind

from decoding_signed_nae_on_triangulated_surfaces import affine_solve
from fourier_moments_on_canonical_xor_trees import fwht
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import local_tables


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def character(mask, word):
    return -1 if (mask & word).bit_count() % 2 else 1


def summed_spectrum(tables, names):
    """Return normalized rational coefficients on compact indices in the supplied order."""
    positions = {name: i for i, name in enumerate(names)}
    total = Counter()
    for table in tables:
        sites = table.sites
        n = len(sites)
        # Tuple enumeration changes the last coordinate fastest.
        indices = [1 << positions[v] for v in reversed(sites)]
        values = [table.costs[b] for b in product((0, 1), repeat=n)]
        for mask, numerator in enumerate(fwht(values)):
            if numerator:
                support = sum(indices[j] for j in bits(mask))
                total[support] += Fraction(numerator, len(values))
    return {row: a for row, a in total.items() if a}


def coordinates(rows):
    """Express each supplied form in the first independent subsequence."""
    echelon, basis, representations = {}, [], {}
    for row in rows:
        if row in representations:
            continue
        residual, coeff = row, 0
        while residual:
            lead = residual.bit_length() - 1
            if lead not in echelon:
                unit = 1 << len(basis)
                basis.append(row)
                echelon[lead] = (residual, coeff ^ unit)
                coeff = unit
                break
            vector, combination = echelon[lead]
            residual ^= vector
            coeff ^= combination
        representations[row] = coeff
    return basis, representations


def direct_sum_blocks(local_coefficients):
    """Fundamental circuits connect their basis coordinates within each independent block."""
    components = UnionFind()
    for row in local_coefficients:
        components.union(*bits(row))
    groups = defaultdict(dict)
    for row, a in local_coefficients.items():
        root = components[next(bits(row))]
        groups[root][row] = a
    return list(groups.values())


def minimize_block(block, state_bits):
    """Use a truth table or a minimum-weight syndrome repair and return the basis values."""
    indices = sorted({i for row in block for i in bits(row)})
    rank, nullity = len(indices), len(block) - len(indices)
    if min(rank, nullity) > state_bits:
        raise ValueError("the measured Fourier block exceeds the exact state budget")
    if rank <= nullity:
        compressed = {i: j for j, i in enumerate(indices)}
        spectrum = [0] * (1 << rank)
        for row, a in block.items():
            spectrum[sum(1 << compressed[i] for i in bits(row))] = a
        values = fwht(spectrum)
        best = min(range(len(values)), key=values.__getitem__)
        return sum(1 << i for j, i in enumerate(indices) if best >> j & 1)

    dependents = [row for row in block if row.bit_count() > 1]
    columns = dict.fromkeys(block, 0)
    for j, row in enumerate(dependents):
        check = 1 << j
        columns[row] = check
        for i in bits(row):
            columns[1 << i] |= check
    target = preferred_basis = 0
    for row, a in block.items():
        if a > 0:
            target ^= columns[row]
            if row.bit_count() == 1:
                preferred_basis |= row
    # The second entry records flips of basis values for reconstructing the word.
    best = {0: (0, 0)}
    for row, col in columns.items():
        if not col:
            continue
        following = best.copy()
        penalty = 2 * abs(block[row])
        basis_flip = row if row.bit_count() == 1 else 0
        for syndrome, (weight, flipped) in best.items():
            new = syndrome ^ col
            offer = weight + penalty
            if new not in following or offer < following[new][0]:
                following[new] = (offer, flipped ^ basis_flip)
        best = following
    return preferred_basis ^ best[target][1]


@dataclass
class FourierWord:
    word: int
    loss: Fraction
    uniform_mean: Fraction
    signed_lower: Fraction
    slice_mean: Fraction
    tail_weight: Fraction
    blocks: tuple


def decode_spectrum(spectrum, state_bits, keep=None):
    """Optimize an entire retained span, then round its uniform affine fiber by conditional means."""
    if state_bits < 0 or any(row < 0 for row in spectrum):
        raise ValueError("nonnegative masks and state budget are required")
    rows = sorted(row for row, a in spectrum.items() if row and a)
    retained = rows if keep is None else list(dict.fromkeys(keep))
    retained_set = set(retained)
    if not retained_set <= set(rows):
        raise ValueError("retained generators must have nonzero measured coefficients")
    basis, rep = coordinates(retained + rows)
    rank = sum(row in retained_set for row in basis)
    inside = {rep[row]: spectrum[row] for row in rows if rep[row].bit_length() <= rank}
    blocks = direct_sum_blocks(inside)
    values = 0
    sizes = []
    for block in blocks:
        local_rank = sum(row.bit_count() == 1 for row in block)
        sizes.append((local_rank, len(block) - local_rank))
        values |= minimize_block(block, state_bits)
    mean = spectrum.get(0, 0)
    slice_mean = mean + sum(a * character(row, values) for row, a in inside.items())
    layers = defaultdict(list)
    for row in rows:
        level = rep[row].bit_length() - 1
        if level >= rank:
            layers[level].append((rep[row], spectrum[row]))
    for i in range(rank, len(basis)):
        signed = sum(a * character(coord, values) for coord, a in layers[i])
        if signed > 0:
            values |= 1 << i
    output, _ = affine_solve((row, (values >> i) & 1) for i, row in enumerate(basis))
    loss = mean + sum(spectrum[row] * character(row, output) for row in rows)
    tail = sum(abs(a) for layer in layers.values() for _, a in layer)
    lower = mean - sum(abs(spectrum[row]) for row in rows)
    if loss > slice_mean:
        raise ArithmeticError("the conditional completion increased its measured mean")
    return FourierWord(output, loss, mean, lower, slice_mean, tail, tuple(sorted(sizes)))


def spectral_word(clauses, bit_budget, state_bits, keep=None):
    model = ExteriorComponents(clauses)
    names = sorted(model.pivots)
    spectrum = summed_spectrum(local_tables(model, bit_budget).values(), names)
    result = decode_spectrum(spectrum, state_bits, keep)
    pins = {p: result.word >> i & 1 for i, p in enumerate(names)}
    cost, word = model.complete_pivots(pins, bit_budget)
    if cost != result.loss:
        raise ArithmeticError("the Fourier value differs from the completed signed word")
    return cost, word, result


def bank_options(model, c):
    """Each of the four exterior assignments activates a list of signed pivot units."""
    sites = model.sites[c]
    if len(sites) != 2:
        raise ValueError("a bank must have exactly two exterior sites")
    groups = []
    for pair in product((0, 1), repeat=2):
        x = dict(zip(sites, pair))
        group = (p for p, a, b in model.by_component[c]
                 if x[abs(a)] == (a < 0) and x[abs(b)] == (b < 0))
        groups.append(tuple(sorted(group)))
    return tuple(sorted(groups))


def opposite_bank(bank):
    return tuple(sorted(tuple(sorted(-p for p in group)) for group in bank))


def minimum_bank_word(banks, state_limit):
    """Enumerate one exterior corner per distinct bank, optimizing all shared pivot bits."""
    choices = [(options, weight) for options, weight in banks.items()]
    if prod(len(options) for options, _ in choices) > state_limit:
        raise ValueError("the distinct bank choices exceed the supplied enumeration budget")
    choices.sort(key=lambda t: -t[1])
    sites = sorted({abs(p) for bank, _ in choices for group in bank for p in group})
    position = {v: i for i, v in enumerate(sites)}
    indexed = [([[(position[abs(p)], int(p < 0)) for p in group] for group in bank], weight)
               for bank, weight in choices]
    counts = [[0, 0] for _ in sites]
    incumbent, witness = None, None

    def visit(i, score):
        nonlocal incumbent, witness
        if incumbent is not None and score >= incumbent:
            return
        if i == len(indexed):
            incumbent = score
            witness = {v: int(pair[1] < pair[0]) for v, pair in zip(sites, counts)}
            return
        options, weight = indexed[i]
        for literals in options:
            extra = 0
            for p, wrong in literals:
                before = min(counts[p])
                counts[p][wrong] += weight
                extra += min(counts[p]) - before
            visit(i + 1, score + extra)
            for p, wrong in literals:
                counts[p][wrong] -= weight

    visit(0, 0)
    return incumbent, witness


def paired_bank_word(clauses, *, small_bits=10, bank_limit=65536, state_bits=12):
    """Read complement-paired banks, optimize their cells, and price the odd characters jointly."""
    model = ExteriorComponents(clauses)
    names = sorted(model.pivots)
    positions = {p: i for i, p in enumerate(names)}
    classes = UnionFind(names)
    bank_list, small = [], []
    for c, sites in model.sites.items():
        neighbors = tuple(model.interaction[c])
        if len(sites) + len(neighbors) <= small_bits:
            small.append(model._pivot_table(c, neighbors))
        elif len(sites) == 2:
            bank = bank_options(model, c)
            bank_list.append((neighbors[0], bank))
            classes.union(*neighbors)
        else:
            raise ValueError("a large exterior table is outside the two-site bank class")
    cells = defaultdict(Counter)
    for p, bank in bank_list:
        cells[classes[p]][bank] += 1
    pins = dict.fromkeys(names, 0)
    bulk = 0
    for banks in cells.values():
        if any(banks[opposite_bank(bank)] != count for bank, count in banks.items()):
            raise ValueError("the measured bank sum lacks the certified simultaneous flip")
        cost, local = minimum_bank_word(banks, bank_limit)
        bulk += cost
        pins.update(local)
    root_names = sorted({classes[p] for p in names})
    root_positions = {p: i for i, p in enumerate(root_names)}
    cell = [1 << root_positions[classes[p]] for p in names]
    initial = sum(pins[p] << positions[p] for p in names)
    before = summed_spectrum(small, names)
    projected = Counter()
    for row, a in before.items():
        mask = 0
        for i in bits(row):
            mask ^= cell[i]
        projected[mask] += a * character(row, initial)
    flips = decode_spectrum(projected, state_bits)
    for p in names:
        pins[p] ^= int(bool(cell[positions[p]] & flips.word))
    cost, word = model.complete_pivots(pins, small_bits)
    lower = bulk + before.get(0, 0) - sum(abs(a) for row, a in before.items() if row)
    if cost != bulk + flips.loss or cost < lower:
        raise ArithmeticError("the recovered bank flips changed the measured signed price")
    return cost, word, lower, flips


def native_fourier_word(printed, solver, **options):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    cost, raw, *certificate = solver(source, **options)
    full = _physical_word(printed, source, decorated, mapping, raw, cost)
    return cost, full, certificate
