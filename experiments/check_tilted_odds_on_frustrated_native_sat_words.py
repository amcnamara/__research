"""Compare calibrated, adversarially inaccurate row replies on both full native printers."""

from random import Random

import networkx as nx

from centering_the_odds_of_one_pinned_signed_sat_row import CALIBRATION_ERROR, calibrated_profile
from check_noisy_basis_words_on_both_physical_sat_printers import physical


if __name__ == "__main__":
    rng = Random(6663129)
    for graph in (nx.complete_graph(4),nx.cubical_graph()):
        for decorated in (False,True):
            result = physical(graph,decorated,rng,calibrated_profile,CALIBRATION_ERROR)
            assert result[4] <= 19*result[3]
            print("Print, names, rows, rank, addressed reads, weight bits, threshold and losses",
                  result,flush=True)
    for decorated in (False,True):
        result = physical(nx.complete_graph(4),decorated,rng,calibrated_profile,
                          CALIBRATION_ERROR,balanced=True)
        assert 2*result[3] < result[4] <= 19*result[3]
        print("Alternating signed occurrences on the same physical addresses",result,flush=True)
