"""Count a cyclic bank of flags into replicated binary digits with one shared anchor."""

from fractions import Fraction

from alternating_heads_in_native_phases import cycle_clauses
from check_sat_loss_at_five_row_junctions import print_native


class NativeAnchorCount:
    """Slots number clause blocks within one edge. Flags and digits use last path bits.

    An H gate names its physical qubits. A cost layer lists (slot, angle/pi);
    addressed_rows expands it into actual signed clauses with those angles.
    A phase of angle pi*a multiplies a failed row by exp(-i*pi*a).
    """

    def __init__(self, k, decorated=False, *, flag_slot=0, digit_slots=None):
        if type(k) is not int or k < 4 or k % 2:
            raise ValueError("the printed cycle needs an even number of sites at least four")
        self.k = k
        ell = (k-1).bit_length()
        self.flag_slot = flag_slot
        self.digit_slots = tuple(range(1, ell+2) if digit_slots is None else digit_slots)
        slots = (flag_slot, *self.digit_slots)
        if (len(self.digit_slots) != ell+1 or len(set(slots)) != len(slots)
                or any(type(s) is not int or not 0 <= s < 4*ell for s in slots)):
            raise ValueError("need distinct printed slots for the flag and ceil(log2(k))+1 digits")
        self.anchor, self.size, blocks = print_native(cycle_clauses(k), decorated)
        self.banks = {}
        self.closing_rows = {}
        for slot in slots:
            blocks_at_slot = blocks[slot::4*ell]
            self.banks[slot] = tuple(-block[-3][1] for block in blocks_at_slot)
            self.closing_rows[slot] = tuple(row for block in blocks_at_slot
                                           for row in (block[-3], block[-1]))

    def addressed_rows(self, terms):
        for slot, angle in terms:
            for row in self.closing_rows[slot]:
                yield row, angle

    def gates(self):
        """Every sequence of three cost layers deposits one bit, least significant first."""
        for j, digit in enumerate(self.digit_slots):
            phase = ((self.flag_slot, Fraction(1, 1 << j)),) + tuple(
                (old, Fraction(-(1 << i), self.k*(1 << j)))
                for i, old in enumerate(self.digit_slots[:j]))
            anchor = (self.anchor,)
            yield "h", anchor
            yield "cost", phase
            yield "h", anchor
            yield "h", self.banks[digit]
            yield "cost", ((digit, Fraction(1)),)
            yield "h", self.banks[digit]
            yield "h", anchor
            yield "cost", tuple((slot, -angle) for slot, angle in phase)
            yield "h", anchor
