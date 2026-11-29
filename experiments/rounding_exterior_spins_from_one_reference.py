"""Write an ordinary or microscopic word from one proposed row of exterior spin correlations."""

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def reference_word(clauses, correlations):
    grouped = role_rows(clauses)
    rows = [row for star in grouped.values() for row in star]
    sites = {abs(v) for _, a, b in rows for v in (a, b)}
    if set(correlations) != sites or not all(-1 <= x <= 1 for x in correlations.values()):
        raise ValueError("supply one spin correlation in [-1,1] per exterior name")
    candidates = []
    for orientation in (0, 1):
        outside = {v: orientation ^ int(correlations[v] < 0) for v in sites}
        word = optimal_word(rows, outside)
        candidates.append((loss(rows, word), word))
    return min(candidates, key=lambda candidate: candidate[0])


def native_reference_word(printed, correlations):
    """Correlations refer to the observed physical names and their observed spin gauges."""
    printed = tuple(printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    received = {v: abs(mapping[v]) for row in source for v in map(abs, row)}
    canonical = {v: (-1 if mapping[v] < 0 else 1) * correlations[name]
                 for v, name in received.items() if name in correlations}
    if len(canonical) != len(correlations):
        raise ValueError("unknown source name in the supplied physical correlations")
    score, word = reference_word(source, canonical)
    return _physical_word(printed, source, decorated, mapping, word, score), score
