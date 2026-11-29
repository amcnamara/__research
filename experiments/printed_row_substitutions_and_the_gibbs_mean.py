"""Uniform certificates and indexed microscopic edits at the original Gibbs temperature."""

from fractions import Fraction as F
from math import isqrt


TEMPERATURE_POWERS = (224, 192, 160, 128, 96, 64)
EDIT_RADIUS = F(1, 1 << 28)
TOLERANCE = F(1, 1 << 26)


def warm_constants(block_size):
    if block_size not in (19, 25):
        raise ValueError("expected a native block size")
    count = len(TEMPERATURE_POWERS)
    old_coefficient = sum(F(2, 2*w - 15) for w in TEMPERATURE_POWERS) / count
    small = sum(F(1, 4*block_size * 2**(w//2-4)) + F(8192, 2**w)
                for w in TEMPERATURE_POWERS) / count
    return old_coefficient, small


def universal_bounds():
    """Return a lower YES margin, lower NO margin and upper received excess."""
    c, remainder = warm_constants(19)
    yes = (F(3, 32) - c)/(100*39920) - remainder - F(5, 3)*EDIT_RADIUS
    no = F(3, 32*100*39920) - EDIT_RADIUS
    excess = c/(76*8480) + remainder + F(8, 3)*EDIT_RADIUS
    return yes, no, excess


def estimated_mean_from_received_minimum(minimum, rows):
    """Score a received minimum on the promised neighborhood, with a universal offset."""
    if type(rows) is not int or type(minimum) is not int or not 0 <= minimum <= rows or rows < 1:
        raise ValueError("a nonempty list and a possible integral minimum are required")
    return min(F(1), F(minimum, rows) + F(7, 1 << 29))


def anchor_sign_edits(printer, pairs):
    """Yield position and replacement triple for opposite anchor charges in clean groups."""
    if type(pairs) is not int or not 0 <= pairs <= 960*len(printer.invert):
        raise ValueError("requested pairs exceed the available clean gate groups")
    for j in range(pairs):
        gate, position = divmod(j, 960)
        clean, slot = divmod(position, 8)
        first = 16*(124*gate + clean) + 2*slot
        for side in (0, 1):
            start = (first + side + 1)*printer.block_size - 4
            for offset in (1-side, 3-side):
                index = start + offset
                anchor, end, pad = printer.row(index)
                if abs(anchor) != printer.anchor:
                    raise ValueError("the selected microscopic row is not an anchor closure")
                yield index, (-anchor, end, pad)


def packet_row_count(repeats, block_size):
    if type(repeats) is not int or repeats < 1 or block_size not in (19, 25):
        raise ValueError("a positive packet count and native block size are required")

    def square_ceiling(value):
        return (1 + isqrt(value-1))**2

    gates = 15 + 28*repeats
    hubs = square_ceiling(36+72*repeats) + 3*square_ceiling(2+12*repeats) + 66+80*repeats
    return 16*block_size*(124*gates + 156*hubs)
