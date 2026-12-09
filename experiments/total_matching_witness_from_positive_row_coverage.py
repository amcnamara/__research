"""Return a named perfect matching or the all-zero word on the full input cube."""

from dataclasses import dataclass

from optimal_shared_inversions_for_matching_by_forest_parity import (
    OptimalMatchingProgram, compile_optimal_matching,
)


@dataclass
class TotalMatchingProgram:
    base: OptimalMatchingProgram
    accepted: int
    incidence: tuple


def compile_total_matching(n):
    """Append only positive gates to the forest-parity matching circuit."""
    base = compile_optimal_matching(n)
    c = base.circuit
    covered = [c.fold(14, base.incidence[i*n:(i+1)*n], 0) for i in range(n)]
    accepted = c.fold(8, covered, 1)
    return TotalMatchingProgram(base, accepted, tuple(c.both(accepted,e) for e in base.incidence))
