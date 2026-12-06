"""Compare two ordinary SAT encodings and the old word services on the same connected source."""

from collections import Counter
from fractions import Fraction

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_essential_cycle_terms_on_punctured_physical_sat_sources import read_requests
from check_physical_sat_matches_against_two_old_center_rules import connected_requests
from essential_cycle_terms_on_punctured_physical_sat_sources import cyclic_requests
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components, matching_deficit


def connected_controls(forced, neutral, blocks):
    first = connected_requests(blocks)
    second, _ = cyclic_requests(forced, neutral)
    # Both positions are private singleton options in a leaf with an untouched double.
    left, right = first[2][1], second[2][1]
    assert left > 0 and right > 0
    assert sum(abs(v) == left for row in first for v in row) == 1
    assert sum(abs(v) == right for row in second for v in row) == 1
    offset = max(abs(v) for row in first for v in row)

    def spell(lit):
        image = -left if abs(lit) == right else offset + abs(lit)
        return image if lit > 0 else -image

    return first + [tuple(map(spell, row)) for row in second]


def distributive_rows(requests):
    return [(*row[:3], lit) for row in requests for lit in row[3:]]


def check(forced, neutral, blocks):
    requests = connected_controls(forced, neutral, blocks)
    assert len(requests) == 812*forced + 6*neutral + 23 + 253*blocks
    assert max(Counter(abs(v) for row in requests for v in row).values()) <= 4
    direct = distributive_rows(requests)
    assert len({frozenset(row) for row in direct}) == len(direct)
    scopes = {i: tuple(map(abs, row)) for i, row in enumerate(direct)}
    assert nx.is_connected(nx.Graph((~i, v) for i, row in scopes.items() for v in row))
    core_names = set()
    for b in range(blocks):
        hard = distributive_rows(requests[253*b+18:253*(b+1)])
        names = {abs(v) for row in hard for v in row}
        assert len(hard) == 470 and len(names) == 447 and not core_names & names
        core_names.update(names)
    direct_deficit = matching_deficit(scopes)
    assert direct_deficit >= 23*blocks
    source = read_requests(requests)
    chart = compile_conflict_components(source, allow_residual=True)
    assert nx.is_connected(nx.Graph((~i, part) for i, parts in chart.scopes.items() for part in parts))
    assert chart.deficits() == (2*forced+1, 2*forced+1)
    assert sum(chart.local_cycle_ranks()) == forced+neutral
    _, aligned = source.aligned_system()
    major_uses = Counter(abs(lit) for row in aligned.values() for lit in row)
    assert max(major_uses.values()) == 6
    conditional_bits, conditional_loss = source.conditional_word()
    assert all(not conditional_bits[8*b+j] for b in range(blocks) for j in range(1, 8))
    earlier = source.cost(source.conflict_word())
    majority = source.cost(majority_word(source.rows))
    model = source.conflict_model(allow_residual=True)
    assert model is not None and source.cost(model) == 0
    assert min(conditional_loss, earlier) >= blocks and majority >= 6*blocks
    assert len({frozenset(map(abs, row)) for row in source.rows}) == len(source.rows)
    literal_uses = Counter(v for row in source.rows for v in row)
    assert all(literal_uses[lit] + literal_uses[-lit] == 5 and literal_uses[-lit] for lit in literal_uses)
    print("forced, neutral, blocks, old rows, direct/physical deficit, conditional/earlier/majority/cyclic loss:",
          forced, neutral, blocks, len(source.rows), direct_deficit, 2*forced+1,
          conditional_loss, earlier, majority, source.cost(model), flush=True)


if __name__ == "__main__":
    for parameters in ((1, 4, 1), (1, 4, 4), (2, 16, 16)):
        check(*parameters)
    # For q=s=4^t, t<=q/4, and the number of ternaries is at most 25m+25.
    assert 25*(812//4+6+253)+Fraction(25*23+25, 4) < 12_000
    assert Fraction(2**50, 12_000) > 41_917_500_000
    assert 2**49 >= 100*15*12_000
