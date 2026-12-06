"""Score all numbered raw sites and both native printers on a scrambled odd SAT cover."""

import argparse
import json
from pathlib import Path

import numpy as np

from binary_subclauses_by_the_signed_types_in_a_received_sat_prism import typed_binary_prism_center
from check_complete_words_on_a_hidden_two_sheet_sat_prism import measure_raw_prism_words, native_packet, target_models
from check_signed_three_state_phases_through_scrambled_prism_covers import protected_cover
from compact_numbered_raw_rings_for_large_prism_witness_checks import HOLES
from complete_folded_prices_from_three_bipartite_horn_matchings import cheapest_matching_color
from ternary_edge_factors_from_signed_sat_clauses import SPECIAL_SHIFTS, matching_tables
from three_state_phases_from_unordered_signed_sat_prism_clauses import three_state_prism_center


def replay():
    source = protected_cover(1)
    solvers = (("typed", three_state_prism_center), ("previous", typed_binary_prism_center),
               ("color", cheapest_matching_color))
    ring, words, failed, raw, logs = measure_raw_prism_words(source, solvers, 5251931)
    assert raw["clauses"] == 14_895_000 and raw["sites"] == 8_937_000
    assert logs["typed"]["method"] == "unordered" and logs["typed"]["nullity"] == 1 and logs["typed"]["rainbow"]
    assert len(failed["typed"]) == 0 and len(failed["previous"]) == 1 and not logs["previous"]["dropped"]
    assert len(failed["color"]) == min(logs["color"]["costs"]) and len(failed["color"]) > 0
    hist = np.bincount(ring.masks, minlength=256)
    accepted = set(matching_tables()) | set(SPECIAL_SHIFTS)
    rejected = sum(int(n) for mask, n in enumerate(hist) if (255 ^ mask) not in accepted)
    antipodal = sum(int(n) for mask, n in enumerate(hist) if len(HOLES[mask]) == 2 and
                    HOLES[mask][0] ^ HOLES[mask][1] == 7)
    assert rejected == 4 * len(ring.old) and antipodal == len(ring.old)
    print("Numbered nonexchange scopes and nonbinary nomination lows", rejected, antipodal, flush=True)
    models = {k: target_models(ring, words, failed, k) for k in ("previous", "color")}
    native = native_packet({k: r for k, (_, r) in models.items()})
    print("Raw matching prices", logs["color"]["costs"], flush=True)
    print("Both native prices", {k: [f["unsatisfied"] for f in fs.values()] for k, fs in native.items()}, flush=True)
    return {"raw": raw, "sites": {k: site for k, (site, _) in models.items()}, "native": native}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words", action="store_true")
    args = parser.parse_args()
    output = json.dumps(replay(), indent=2) + "\n"
    path = Path(__file__).with_name("complete_three_state_words_on_a_hidden_odd_sat_prism.json")
    if args.write_words:
        path.write_text(output)
    else:
        assert path.read_text() == output
