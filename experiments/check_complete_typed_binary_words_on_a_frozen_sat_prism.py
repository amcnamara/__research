"""Price the source-only binary reader, complementary fallback and one received priority draw."""

import argparse
import json
from pathlib import Path
from random import Random

from binary_subclauses_by_the_signed_types_in_a_received_sat_prism import typed_binary_prism_center
from check_complete_words_on_a_hidden_two_sheet_sat_prism import measure_raw_prism_words, native_packet, target_models
from check_typed_binary_choices_on_frozen_prism_covers import frozen_cover
from recovering_the_old_formula_from_signed_prism_conflicts import prism_center_word
from two_literal_priorities_on_ordinary_covers import degree_biased_order, priority_pairs, verified_word
from two_point_clause_roles_on_the_received_signed_sat_prism import two_point_prism_center


def priority_with_fair_fallback(price, record):
    def select(rows):
        rng = Random(5251854)
        order = degree_biased_order(rows, 100, rng)
        binary = verified_word(rows, priority_pairs(rows, order))
        record["certificate"] = binary is not None
        return {v: rng.randrange(2) for v in sorted(order)} if binary is None else binary
    return prism_center_word(price, record, choose=select)


def replay():
    source = frozen_cover(1, 5251851)
    solvers = (("typed", typed_binary_prism_center), ("previous", two_point_prism_center),
               ("priority", priority_with_fair_fallback))
    ring, words, failed, raw, logs = measure_raw_prism_words(source, solvers, 5251853)
    assert raw["clauses"] == 13_240_000 and raw["sites"] == 7_944_000
    assert logs["typed"]["types"] == 7 and len(failed["typed"]) == 0
    assert logs["previous"]["trials"] == 3**7 and len(failed["previous"]) == 2
    assert not logs["priority"]["certificate"] and len(failed["priority"]) > 0
    models = {k: target_models(ring, words, failed, k) for k in ("previous", "priority")}
    native = native_packet({k: r for k, (_, r) in models.items()})
    print("Acquired binary choices", logs["typed"]["dropped"], logs["typed"]["binary_calls"], flush=True)
    print("Both native prices", {k: [f["unsatisfied"] for f in fs.values()] for k, fs in native.items()}, flush=True)
    return {"raw": raw, "sites": {k: site for k, (site, _) in models.items()}, "native": native}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words", action="store_true")
    args = parser.parse_args()
    output = json.dumps(replay(), indent=2) + "\n"
    path = Path(__file__).with_name("complete_typed_binary_words_on_a_frozen_sat_prism.json")
    if args.write_words:
        path.write_text(output)
    else:
        assert path.read_text() == output
