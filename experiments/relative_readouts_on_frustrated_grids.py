"""Print a fully frustrated grid on fixed matching cycles and read its cell signs from native rows."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil

from bounded_cycles_for_a_sat_bit import error_rates
from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, chart_remainder
from sat_bit_from_ordered_neutral_cycles import NeutralCutCycles


@dataclass
class GridCut:
    variables: int
    edges: list


class TiledGrid(NeutralCutCycles):
    """Number vertices by rows starting at one. Cell signs use the row order of their upper left corners."""

    def __init__(self, rows, columns, signs, repetition, *, connector_repetition=1):
        if min(rows, columns) < 2 or rows % 2 or columns % 2:
            raise ValueError("the grid dimensions must be positive even integers")
        if type(repetition) is not int or repetition < 1:
            raise ValueError("the internal path repetition must be a positive integer")
        if type(connector_repetition) is not int or connector_repetition < 1:
            raise ValueError("the connector repetition must be a positive integer")
        self.cells = []
        gauge = {}
        for i in range(0, rows, 2):
            for j in range(0, columns, 2):
                y = 1+i*columns+j
                gauge[y] = len(self.cells)
                self.cells.append((y, y+1, y+columns+1, y+columns))
        if len(signs) != len(self.cells) or any(s not in (0, 1) for s in signs):
            raise ValueError("one binary sign per cell is required")
        weights = {}
        for y, p, f, q in self.cells:
            weights[y, p] = weights[p, f] = 4*repetition
            weights[y, q] = weights[q, f] = repetition
        edges, self.multiplicities, self.probe_terms = [], [], []
        degree = Counter()
        for i in range(rows):
            for j in range(columns):
                v = 1+i*columns+j
                neighbors = []
                if j+1 < columns:
                    neighbors.append((v+1, i % 2))
                if i+1 < rows:
                    neighbors.append((v+columns, 0))
                for w, parity in neighbors:
                    if v in gauge and w == v+1:
                        self.probe_terms.append(len(edges))
                    for u in (v, w):
                        if u in gauge:
                            parity ^= signs[gauge[u]]
                    weight = weights.get((v, w), connector_repetition)
                    edges.append((v, w, parity))
                    self.multiplicities.append(weight)
                    degree[v] += weight
                    degree[w] += weight
        n = rows*columns
        self._allocate(GridCut(n, edges), 1, (0, *(3+degree[v] for v in range(1, n+1))),
                       [], edge_multiplicities=self.multiplicities)

    def read_signs(self, ring, row_at):
        """Use the public slots and one original output-pin row per cell on the promised printer."""
        if ring.sites != self.width:
            raise ValueError("the ring has different public dimensions")
        signs = []
        for edge in self.probe_terms:
            position = 8*CONTROLS**2*self.term_offsets[edge]+1
            positive_rail = self.term_ports[edge][1] & ~1
            row = row_at(position)
            for bit in (0, 1):
                original = ((positive_rail ^ bit)*CONTROLS)*ring.repeats
                if row == ring.row(original):
                    signs.append(bit)
                    break
            else:
                raise ValueError("the promised first crossed output pin is missing")
        return tuple(signs)


def physical_repetition(repeats=200000, equality=190, spacer=190):
    """Return the fixed cell repetition and a rigorous lower bound on a repaired word's log gain."""
    if (2559**repeats << 96) > 2560**repeats or repeats < CONTROLS:
        raise ValueError("the work controls require more repetitions")
    theta, zeta, _ = chart_remainder(repeats, equality, spacer)
    g = GAIN*theta
    local = error_rates(repeats, equality, spacer)[3]
    if zeta > Fraction(1, 16) or 256*local > g:
        raise ValueError("the local physical remainder exceeds the cell margin")
    repetition = max(8, ceil(64/g))
    gain = g*(3*repetition-4)/4-(26*repetition+20)*local-1
    return repetition, gain
