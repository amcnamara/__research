"""Directly count the row choices before reducing reciprocal contacts to paths and cycles."""
from collections import Counter
from itertools import product

import networkx as nx
from check_rotation_covers_and_profile_costs_at_the_prism_marker import literal
from exchanged_latin_blocks_at_the_prism_marker import parallel,routing,exchange
from independent_sets_on_paired_rotation_contacts import PairedRotations,assignments
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin


def compare(route,tags):
    rows = exchange(route,tags)
    answers = {ids for ids,valid in literal(rows) if valid}
    try:
        RoutedLatin(rows,1)
    except ValueError as e:
        assert str(e)=="expected at least one private color and paired routes"
    else:
        raise AssertionError("unexpected anchor")
    for marker in range(3):
        model = PairedRotations(rows,marker)
        actual = []
        for s in assignments(model.graph):
            w = model.lift(s)
            assert model.read(w)==s and bool(model.marked(s))==(marker in w)
            actual.append(w)
        assert Counter(actual)==Counter(answers)
    return tuple((len(answers)-n,n) for j in range(3) for n in [sum(j in w for w in answers)])


if __name__=="__main__":
    options = [a for a in product(range(3),repeat=3) if len(set(a))==2]
    hist = Counter(compare(parallel(),t) for t in product(options,repeat=2))
    print("all two-cell orientations",hist)
    assert hist[((2,1),)*3]==108 and sum(hist.values())==324
    assert compare(parallel(),[(1,1,2),(1,2,1)])==((0,1),(1,0),(1,0))
    # A four-cell cycle and two isolated paths. Each cycle vertex excludes one chord.
    k = nx.cycle_graph(4)
    k.add_edges_from(((0,2),(1,3)))
    assert compare(routing(k),[(1,1,2)]*4)==((3,2),(4,1),(3,2))
    print("cycle plus two paths and all three marked rotations verified")
