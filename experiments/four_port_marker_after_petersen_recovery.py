"""Compose the unmarked six-terminal inverse with the four-cut solver."""
from deciding_the_coupled_marker_on_recognized_cubic_reductions import Marker, decide
from four_edge_cuts_at_the_coupled_coloring_marker import solve
from recovering_a_coupled_flow_through_petersen_six_terminals import Transfer, valid


def recovered_coloring(graph):
    try:
        return solve(graph)
    except ValueError:
        pass
    # Each successful transfer reduces the order by a factor of thirteen.
    try:
        transfer = Transfer(graph)
    except ValueError:
        # The original reader retains its other cases, including its Outside exception.
        return decide(graph)
    colors = recovered_coloring(transfer.base)
    if colors is None:
        return None
    result = transfer.lift(colors)
    assert valid(graph, result)
    return result


class FourPortMarker(Marker):
    """The inherited rare count always uses the original, uncontracted guard."""
    def __init__(self, guard):
        self.guard = guard
        self.colors = recovered_coloring(guard.graph)
        self.unit = guard.unit
