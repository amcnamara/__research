"""Read latent two-qubit factors from the vector spaces of alternating forms on named row planes."""

from collections import Counter
from functools import reduce
from operator import xor

from affine_overlap_cuts import intersection
from coupled_two_qubit_tables_for_strict_pauli_lines import coupled_bit, round_strict_lines
from exterior_pair_waves_before_pivot_repair import role_rows
from inferring_pauli_operators_from_signed_clause_parities import (
    full_literal_parities, quotient_labels, support, symplectic_generators,
)
from recovering_signed_five_row_paths import recover_printed_junctions
from recovering_small_tensor_factors_from_signed_stars import solve_signs
from rounding_linear_assignments_on_signed_literals import echelon
from rounding_named_pauli_clause_measurements import multiply, ordinary_loss
from rounding_products_of_contextual_pauli_lines import construct
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from visible_sharing import kernel_basis


def wedge(a, b, dimension):
    """Pack the upper triangle in increasing column order."""
    bits = 0
    base = 0
    for j in range(1, dimension):
        low = (1 << j)-1
        if (b >> j) & 1:
            bits ^= (a & low) << base
        if (a >> j) & 1:
            bits ^= (b & low) << base
        base += j
    return bits


def alternating_matrix(mask, d):
    rows = [0]*d
    base = 0
    for j in range(1, d):
        part = (mask >> base) & ((1 << j)-1)
        rows[j] ^= part
        for i in support(part):
            rows[i] ^= 1 << j
        base += j
    return rows


def canonical_span(vectors):
    basis = echelon(vectors)
    ordered = sorted(basis)
    for i, p in enumerate(ordered):
        for q in ordered[i+1:]:
            if (basis[q] >> p) & 1:
                basis[q] ^= basis[p]
    return tuple(basis[p] for p in ordered)


def split_images(maps):
    """Split a sum of rank-four coordinate forms using just matrix images, also in characteristic two."""
    images = [canonical_span(rows) for rows in maps]
    blocks = set()
    for i, active in enumerate(images):
        pieces = [active]
        for j, overlap in enumerate(images):
            if i == j:
                continue
            difference = canonical_span(a ^ b for a, b in zip(maps[i], maps[j]))
            refined = []
            for part in pieces:
                positive = canonical_span(intersection(part, overlap))
                negative = canonical_span(intersection(part, difference))
                if len(positive)+len(negative) != len(part) or intersection(positive, negative):
                    raise ValueError("the form images do not split into independent sectors")
                refined.extend(v for v in (positive, negative) if v)
            pieces = refined
        blocks.update(pieces)
    if not blocks or any(len(v) != 4 for v in blocks):
        raise ValueError("the observed forms do not separate four-dimensional factors")
    if len(canonical_span(row for block in blocks for row in block)) != 4*len(blocks):
        raise ValueError("the recovered factors share a dual direction")
    return sorted(blocks)


def factors(clauses, ambient=None, pivot_names=None):
    """Recover named local axes. Optional ambient directions require no choice of tensor basis."""
    relations = full_literal_parities(clauses)
    names = sorted({v for scope, _ in relations for v in scope})
    if ambient is None:
        labels, d = quotient_labels(names, relations)
    else:
        labels = {v: ambient[v] for v in names}
        if any(a < 0 for a in labels.values()):
            raise ValueError("binary directions must be nonnegative")
        pivots = sorted(echelon(set(labels.values())))
        d = len(pivots)
        if pivots != list(range(d)):
            compress = {a: sum(((a >> p) & 1) << i for i, p in enumerate(pivots)) for a in set(labels.values())}
            labels = {v: compress[a] for v, a in labels.items()}
    pairs = set()
    for (a, b, c), _ in relations:
        if labels[a] ^ labels[b] != labels[c]:
            raise ValueError("a row fails its unsigned direction equation")
        pairs.add(tuple(sorted((labels[a], labels[b]))))
    forms = kernel_basis((wedge(a, b, d) for a, b in pairs), d*(d-1)//2)
    probes = (canonical_span(labels[v] for v in pivot_names) if pivot_names is not None
              else tuple(1 << i for i in range(d)))
    maps = []
    for f in forms:
        rows = alternating_matrix(f, d)
        image_map = tuple(reduce(xor, (rows[i] for i in support(p)), 0) for p in probes)
        if any(image_map):
            maps.append(image_map)
    # Old-sector forms can induce dependencies after restricting one argument to the pivots.
    encoding = echelon(sum(x << (i*d) for i, x in enumerate(m)) for m in maps)
    maps = [tuple((value >> (i*d)) & ((1 << d)-1) for i in range(len(probes)))
            for value in encoding.values()]
    blocks = split_images(maps)
    digits = {v: [] for v in names}
    for block in blocks:
        local = {v: sum(((a & h).bit_count() % 2) << i for i, h in enumerate(block))
                 for v, a in labels.items()}
        dual = kernel_basis({wedge(local[s[0]], local[s[1]], 4) for s, _ in relations}, 6)
        if len(dual) != 1:
            raise ValueError("the local line equations do not select a unique commutator")
        width, coordinate = symplectic_generators(alternating_matrix(dual[0], 4))
        if width != 2:
            raise ValueError("a recovered local form is degenerate")
        change = [reduce(xor, (coordinate[i] for i in support(a)), 0) for a in range(16)]
        for v, a in local.items():
            digits[v].append(change[a])
    return {v: tuple(axes) for v, axes in digits.items()}, (d, len(forms), len(maps))


def recover_signs(clauses, digits):
    """Private once-used names can absorb their row phase without entering the shared elimination."""
    counts = Counter(abs(v) for row in clauses for v in row)
    if min(counts.values()) > 1:
        return solve_signs(clauses, digits)
    shared = []
    private = []
    for row in clauses:
        leaf = next((abs(v) for v in row if counts[abs(v)] == 1), None)
        if leaf is None:
            shared.append(row)
        else:
            private.append((row, leaf))
    table = {v: (a, 0) for v, a in digits.items()}
    names = {abs(v) for row in shared for v in row}
    table.update(solve_signs(shared, {v: digits[v] for v in names}))
    for row, leaf in private:
        a, b, c = (digits[abs(v)] for v in row)
        if any((x ^ y) != z for x, y, z in zip(a, b, c)):
            raise ValueError("a row with a private name has an incorrect direction")
        phase = sum(multiply(x, y, 2) for x, y in zip(a, b))
        if phase % 2:
            raise ValueError("a private row anticommutes")
        bit = (1 + phase//2 + sum((v < 0) + table[abs(v)][1] for v in row)) % 2
        table[leaf] = (digits[leaf], bit)
    return table


def cheapest_pivots(groups, word):
    word = dict(word)
    for pivot, rows in groups.items():
        critical = [0, 0]
        for p, a, b in rows:
            if word[abs(a)] == (a < 0) and word[abs(b)] == (b < 0):
                critical[int(p < 0)] += 1
        word[pivot] = int(critical[1] < critical[0])
    return word


def _read_factors(clauses, groups, ambient):
    digits, dimensions = factors(clauses, ambient, None if ambient is not None else groups)
    table = recover_signs(clauses, digits)
    r = len(next(iter(digits.values())))
    strict = all(len({a, b, c, 0}) == 4 for row in clauses
                 for a, b, c in zip(*(digits[abs(v)] for v in row)))
    if strict:
        direct = cheapest_pivots(groups, {v: s ^ coupled_bit(a) for v, (a, s) in table.items()})
        if r <= 4:
            fixed, _ = round_strict_lines(clauses, table)
            candidates = (direct, cheapest_pivots(groups, fixed))
            word = min(candidates, key=lambda w: ordinary_loss(clauses, w))
        else:
            word = direct
    else:
        original, _ = construct(clauses, (2,)*r, table)
        word = cheapest_pivots(groups, original)
    return word, r, dimensions


def read_star_word(clauses, ambient=None):
    groups = role_rows(clauses)
    try:
        result = _read_factors(clauses, groups, ambient)
    except ValueError as failure:
        result = None
        reason = failure
    if result is not None and 32*ordinary_loss(clauses, result[0]) < 3*len(clauses):
        return result
    # The fixed structural fallback has a scalar full-product assignment.
    names = {abs(v) for row in clauses for v in row}
    try:
        scalar = recover_signs(clauses, {v: () for v in names})
    except ValueError:
        if result is None:
            raise reason
        return result
    return {v: bit for v, (_, bit) in scalar.items()}, 0, None


def read_native_word(printed, ambient=None):
    hints = () if ambient is None else ambient
    clauses, decorated, mapping = recover_printed_junctions(printed, source_hints=hints)
    word, r, dimensions = read_star_word(clauses, ambient)
    score = ordinary_loss(clauses, word)
    physical = _physical_word(printed, clauses, decorated, mapping, word, score)
    return physical, r, dimensions
