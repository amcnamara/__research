"""Choose an exterior sign frame from numbered native clauses and lift both fitted words."""

from random import Random

from exterior_pair_waves_before_pivot_repair import role_rows
from measured_cuts_on_the_numbered_folded_sat_quotient import numbered_cut_word
from recovering_signed_five_row_paths import recover_printed_junctions


def switch_clauses(printed, flip):
    return tuple(tuple(-lit if abs(lit) in flip else lit for lit in row) for row in printed)


def switch_word(word, flip):
    return {v: bit ^ (v in flip) for v, bit in word.items()}


def anchor_signs(printed):
    """Each exterior site occurs once at its lowest numbered containing pivot."""
    rows, _, mapping = recover_printed_junctions(printed)
    stars = role_rows(rows)
    phases = {}
    for pivot in sorted(stars, key=lambda p: abs(mapping[p])):
        for _, a, b in stars[pivot]:
            for literal in (a, b):
                image = mapping[abs(literal)]
                phases.setdefault(abs(image), (literal < 0) ^ (image < 0))
    return phases


def unsigned_order(printed, exterior):
    """Within equal supports only the signs of nonexterior variables break ties."""
    def key(row):
        return tuple(map(abs, row)), tuple(lit < 0 for lit in row if abs(lit) not in exterior)

    rows = [tuple(sorted(row, key=abs)) for row in printed]
    rows.sort(key=key)
    if any(key(a) == key(b) for a, b in zip(rows, rows[1:])):
        raise ValueError("microscopic rows have ambiguous unsigned ordering")
    return tuple(rows)


def representative(printed, seed=None):
    """Put the first literal at each exterior site in a prescribed sign frame."""
    phases = anchor_signs(printed)
    rng = Random(seed) if seed is not None else None
    flip = frozenset(v for v in sorted(phases)
                     if phases[v] ^ (rng.getrandbits(1) if rng else 0))
    return switch_clauses(unsigned_order(printed, phases), flip), flip


def canonical_cut_word(printed, seed=None):
    """Fit the prescribed representative, then return physical words in the received frame."""
    normalized, flip = representative(printed, seed)
    fit, costs, words = numbered_cut_word(normalized)
    return fit, costs, tuple(switch_word(word, flip) for word in words)
