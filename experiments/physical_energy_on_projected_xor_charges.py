"""Boolean projections to the actual compact signed native lists for ternary XOR charges."""

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from signed_pair_summaries_on_affine_sat import clauses_for
from visible_sharing import kernel_basis


class ChargeProjection:
    """A zero right side on a matching introduces every name before the free packets."""

    def __init__(self, header, body, decorated):
        self.header = tuple(tuple(row) for row in header)
        self.body = tuple(tuple(row) for row in body)
        names = {v for row in self.header for v in row}
        scopes = self.header + self.body
        if (not self.header or not self.body or len(names) != 3 * len(self.header)
                or any(len(row) != 3 or len(set(row)) != 3
                       or any(type(v) is not int or v <= 0 or v not in names for v in row) for row in scopes)):
            raise ValueError("the zero header must partition the positive source names into proper triples")
        all_charges = ((1 << len(self.body)) - 1) << len(self.header)
        self.zeros = IndexedNativePrint(clauses_for(scopes, 0), decorated)
        self.ones = IndexedNativePrint(clauses_for(scopes, all_charges), decorated)
        self.packet_rows = 14 * 124 * 16 * self.zeros.block_size

    def owner(self, row_index):
        if not 0 <= row_index < self.zeros.rows:
            raise IndexError("microscopic row outside the print")
        e = row_index // self.packet_rows - len(self.header)
        return e if 0 <= e < len(self.body) else None

    def row(self, read_charge, row_index):
        """Read at most one body bit, including for the entire three signed fields."""
        e = self.owner(row_index)
        table = self.ones if e is not None and read_charge(e) else self.zeros
        return table.row(row_index)

    def charge_row(self, e):
        """Positivity of the last literal of this numbered row recovers charge e."""
        if not 0 <= e < len(self.body):
            raise IndexError("body charge outside the template")
        gate = 14 * (len(self.header) + e) + 2
        return (124 * gate + 120) * 16 * self.zeros.block_size

    def read_word(self, read_row):
        return sum((read_row(self.charge_row(e))[2] > 0) << e for e in range(len(self.body)))


def body_forms(header, body):
    """Eliminate the private third name in each zero header equation."""
    form = {}
    for i, (a, b, c) in enumerate(header):
        form[a] = 1 << (2*i)
        form[b] = 1 << (2*i+1)
        form[c] = form[a] ^ form[b]
    return [form[a] ^ form[b] ^ form[c] for a, b, c in body]


def charge_checks(header, body):
    forms = body_forms(header, body)
    columns = [sum(((row >> v) & 1) << i for i, row in enumerate(forms))
               for v in range(2 * len(header))]
    return kernel_basis(columns, len(body))
