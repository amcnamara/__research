"""Price signed quartet cuts and backtrace a unate old word on a numbered socket print."""

from collections import Counter, defaultdict
from fractions import Fraction

from anonymous_signed_banks_on_the_full_socket_print import omission_chain
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, recover_original
from removing_copy_indices_from_complete_signed_stars import remove_indices
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def transversal_triples():
    return tuple((i, 5+j, 10+(i+j) % 5) for i in range(5) for j in range(5))


def incidence_double(rows, switches):
    """A sheet switch belongs to one variable occurrence at one clause."""
    return tuple(tuple(2*v+(flip ^ sheet) for v, flip in zip(row, signs, strict=True))
                 for row, signs in zip(rows, switches, strict=True) for sheet in range(2))


def compressed_cut_floor(clauses, piece_size, repetitions, rho, error=0, reuse=1):
    """Lower bound for total crossing mass on the true quotient, in units of list mass."""
    if (clauses <= 0 or piece_size <= 0 or repetitions <= 0 or reuse <= 0
            or not 0 <= rho <= 1 or not 0 <= error <= 1):
        raise ValueError("invalid counts, spectral bound or total variation error")
    shadow = min(Fraction(1), Fraction(piece_size*reuse, clauses))
    return max(0, 1-(rho+(1-rho)*shadow)**repetitions-error)


def signed_cut_cost(counts, pieces):
    """Bill both targets once on every crossing quartet of a complete partition."""
    membership = {}
    for number, piece in enumerate(pieces):
        for v in piece:
            if v in membership:
                raise ValueError("overlapping pieces")
            membership[v] = number
    total = crossing = even_crossing = 0
    for scope, weights in counts.items():
        if len(scope) != 4 or len(set(scope)) != 4 or any(v not in membership for v in scope):
            raise ValueError("expected four partitioned sites in every quartet")
        if any(t not in (0, 1) or type(w) is not int or w < 0 for t, w in weights.items()):
            raise ValueError("invalid signed quartet multiplicities")
        multiplicity = sum(weights.values())
        total += multiplicity
        sizes = Counter(membership[v] for v in scope)
        if len(sizes) > 1:
            crossing += multiplicity
            if all(n % 2 == 0 for n in sizes.values()):
                even_crossing += multiplicity
    return total, crossing, even_crossing


def majority_word(rows):
    votes = Counter()
    for row in rows:
        for lit in row:
            votes[abs(lit)] += 1 if lit > 0 else -1
    return {v: int(balance > 0) for v, balance in votes.items()}


def closest_scope_choices(original, relations, old):
    """Each selected product label minimizes ordinary old-coordinate Hamming distance."""
    labels = []
    for axes, (_, words) in zip(original.local_axes, relations, strict=True):
        requested = tuple((k, old[abs(lit)] ^ (lit < 0)) for k, lit in axes)
        labels.append(min(words, key=lambda label: (sum(label[k] != bit for k, bit in requested), label)))
    return labels


def signed_bank_weights(rows):
    """A full-block quotient retains each base occurrence, including repeated atoms."""
    banks = defaultdict(lambda: [[], []])
    for p, a, b in rows:
        banks[abs(p)][p < 0].append(tuple(sorted((a, b))))
    if not banks or any(len(arm) != 15 for pair in banks.values() for arm in pair):
        raise ValueError("expected fifteen received pairs on both signs")
    return Counter(tuple(sorted(tuple(sorted(arm)) for arm in pair)) for pair in banks.values())


def primary_evaluations(primary_rows):
    """Recover signed names, feasible evaluations and old clauses from the primary banks."""
    weights = signed_bank_weights(primary_rows)
    indices = remove_indices(weights, omit_connectors=False)
    observations = ObservedBanks.from_signed_stars(indices.weights)
    supports = observations.identify_supports(5)
    relations, union = marked_relations(supports)
    original = recover_original(relations, union)
    return indices, relations, original


def primary_exterior(primary_rows, old_word=majority_word):
    indices, relations, original = primary_evaluations(primary_rows)
    choices = closest_scope_choices(original, relations, old_word(original.clauses))
    raw = {}
    for label, (_, witnesses) in zip(choices, relations, strict=True):
        for v, bit in witnesses[label].items():
            if raw.setdefault(v, bit) != bit:
                raise ValueError("incompatible evaluations at a shared right name")
    return {v: raw[abs(w)] ^ (w < 0) for v, w in indices.signed_name.items()}


def numbered_primary_exteriors(source, names, old_word, read_primary):
    """Yield each complete primary reconstruction in the physical signed frame."""
    for length, quotient in full_block_quotients(source, block_lengths(len(source.stars))):
        options = [(quotient.rows, {})]
        try:
            chain = omission_chain(quotient.rows)
            primary = tuple(row for row in quotient.rows if abs(row[0]) not in chain.connector_pivots)
            options.insert(0, (primary, chain.autarky))
        except (KeyError, ValueError, ArithmeticError, StopIteration):
            pass
        for rows, fixed in options:
            try:
                indexed = read_primary(rows, old_word) | fixed
                exterior = {v: indexed[quotient.coordinates[v][0]] ^ quotient.coordinates[v][1]
                            for v in names}
            except (KeyError, ValueError, ArithmeticError, IndexError, StopIteration):
                continue
            yield length, exterior


def closest_numbered_word(printed, old_word=majority_word, *, read_primary=primary_exterior):
    """Return the lowest literal cost seen, saving both the named word and its score."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {star.pivot: source.rows[30*j:30*j+30] for j, star in enumerate(source.stars)}
    names = {abs(x) for row in source.rows for x in row[1:]}
    identity = {abs(lit): abs(lit) for clause in printed for lit in clause}

    def check(exterior):
        return complete_literal_word(printed, source.rows, decorated, identity, stars, exterior)

    return closest_source_word(source,names,old_word,check,read_primary=read_primary)


def closest_source_word(source, names, old_word, check, *, read_primary=primary_exterior):
    """Run the same numbered candidate order with either literal scoring representation."""
    best = check(dict.fromkeys(names, 0))
    if best[1] == 0:
        return best
    pairs = [(a, b) for _, a, b in source.rows]
    opposite = forest_word(pairs)
    if not parity_error(pairs, opposite):
        return check(opposite)
    if read_primary is None:
        return best
    for _, exterior in numbered_primary_exteriors(source, names, old_word, read_primary):
        try:
            for flip in (0, 1):
                candidate = check({v: b ^ flip for v, b in exterior.items()})
                if candidate[1] < best[1]:
                    best = candidate
                    if best[1] == 0:
                        return best
        except (KeyError, ValueError, ArithmeticError, IndexError, StopIteration):
            continue
    return best
