"""Select a two-site parity directly from each signed ternary row on a bipartite exterior."""

from choosing_pivot_polarities_before_exterior_pairs import forest_word, named_two_sat, parity_error
from exterior_pair_waves_before_pivot_repair import role_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_named_pauli_clause_measurements import ordinary_loss
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def shore_word(clauses):
    groups = role_rows(clauses)
    rows = [row for group in groups.values() for row in group]
    exterior_edges = [(abs(a),abs(b)) for _,a,b in rows]
    shores = forest_word(exterior_edges)
    if parity_error(exterior_edges,shores):
        return None
    sites = set(shores) | set(groups)
    for color in (0,1):
        projected = [(p, a if shores[abs(a)]==color else b) for p,a,b in rows]
        partial = forest_word(projected)
        if parity_error(projected,partial):
            partial = named_two_sat(sorted(sites),projected)
            if partial is None:
                continue
        word = {v:partial.get(v,0) for v in sites}
        if ordinary_loss(rows,word):
            raise ArithmeticError("a feasible shore projection lost a ternary clause")
        return word
    return None


def printed_shore_word(printed):
    source,decorated,mapping = recover_printed_junctions(printed)
    word = shore_word(source)
    if word is None:
        return None
    return _physical_word(printed,source,decorated,mapping,word,0)
