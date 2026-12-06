"""Replay all hidden raw sites and both native formats on a connected high-nullity cover."""

import argparse
import json
from pathlib import Path

from check_complete_words_on_a_hidden_two_sheet_sat_prism import measure_raw_prism_words, native_packet, target_models
from check_factored_ternary_phases_on_connected_sat_covers import attached_cover
from complete_folded_prices_from_three_bipartite_horn_matchings import cheapest_matching_color
from factoring_the_remaining_three_state_conditions_in_signed_sat import factored_prism_center
from three_state_phases_from_unordered_signed_sat_prism_clauses import three_state_prism_center


def replay():
    _, source = attached_cover(1)
    solvers = (("typed",factored_prism_center), ("previous",three_state_prism_center),
               ("color",cheapest_matching_color))
    ring, words, failed, raw, logs = measure_raw_prism_words(source,solvers,52510431)
    assert raw["clauses"] == 29_790_000 and raw["sites"] == 17_874_000
    assert [len(failed[k]) for k,_ in solvers] == [0,3,474]
    assert tuple(logs["color"]["costs"]) == (516,533,474)
    one, = logs["typed"]["components"]
    assert one["ranks"] == (1,)*6 and one["trials"] == 8
    print("Received incumbents and phase components", [len(failed[k]) for k,_ in solvers],
          logs["typed"].get("components"),flush=True)
    models = {k:target_models(ring,words,failed,k) for k in ("previous","color")}
    native = native_packet({k:r for k,(_,r) in models.items()})
    for name,formats in native.items():
        hits = name.startswith("previous") or name.startswith("color") and "truncated" not in name
        expected = (56 if name.endswith("0") else 64) if hits else 0
        assert all(word["unsatisfied"] == expected for word in formats.values())
    print("Native counted completions",{k:[x["unsatisfied"] for x in f.values()] for k,f in native.items()},flush=True)
    return {"raw":raw, "sites":{k:site for k,(site,_) in models.items()}, "native":native}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words", action="store_true")
    args = parser.parse_args()
    result = json.dumps(replay(),indent=2)+"\n"
    file = Path(__file__).with_name("complete_factored_phase_words_on_the_hidden_sat_prism.json")
    if args.write_words:
        file.write_text(result)
    else:
        assert result == file.read_text()
