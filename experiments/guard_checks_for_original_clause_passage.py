"""Raw affine tests certifying the original strict verifier on a budget-legal matching."""

from binding_alias_errors_with_one_physical_trit import GuardBinding, error_syndrome_rows, joint_zero_query
from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardDecoder


class PassageChecks:
    def __init__(self, decoder, cap):
        self.decoder, self.cap = decoder, cap
        binding = self.binding = GuardBinding(decoder)
        if type(cap) is not int or not 0 <= cap <= len(binding.order):
            raise ValueError("invalid total disagreement budget")
        repairs = decoder.repairs
        split = repairs.split
        self.width = split.source.variables
        self.loss_budget = (3 * len(decoder.parent.original) - 1) // 32
        self.spacing = None
        complement = 1 << self.width
        if not cap:
            self.forms = (complement | (1 << binding.guard),)
        elif cap <= self.loss_budget:
            # One fewer than this spacing is the largest loss charge per descent.
            self.spacing = 1 + self.loss_budget // cap
            ports = repairs.printed.ports
            guards = [1 << (ports[h][0] - 1) for h in decoder.clause_guards[::self.spacing]]
            changes = [a ^ b for a,b in zip(guards, guards[1:])]
            for group in decoder.parent.copies[1:decoder.parent.variables+1]:
                if (len(group) - 1) // 2 < self.spacing:
                    continue
                marked = group[1::self.spacing]
                values = [1 << (ports[v - 1][0] - 1) for v in marked]
                changes.extend(a ^ b for a,b in zip(values, values[1:]))
            # The number of transitions across all these subsequences is at most twice J.
            bits = error_syndrome_rows(changes, min(2*cap, len(changes)))
            self.forms = tuple(bits) + (complement | guards[0],)
        else:
            aliases = tuple((1 << master) | (1 << (split.original.variables + j))
                            for j, master in enumerate(split.masters))
            self.forms = tuple(error_syndrome_rows(aliases, cap)) + (complement | (1 << binding.guard),)

    @property
    def rows(self):
        smaller, remainder = divmod(len(self.forms), 2)
        return (1 << smaller) + (1 << (smaller + remainder)) - 2

    def query(self):
        return joint_zero_query(self.width, self.forms, self.binding.zeros)

    def accepts(self, raw):
        if type(raw) is not int or not 0 <= raw < 1 << self.width:
            raise ValueError("expected an original split word")
        aligned = raw | (1 << self.width)
        return all((aligned & v).bit_count() % 2 == 0 for v in self.forms)


def unique_chain(cells):
    """Seven forbidden words per overlapping triple, with one printed a second time."""
    if type(cells) is not int or cells < 1:
        raise ValueError("expected a positive number of cells")
    rows = []
    for i in range(cells):
        names = (i+1, cells+i+1, cells+i+2)
        for forbidden in (*range(1,8), 1):
            rows.append(tuple(-v if forbidden >> j & 1 else v for j,v in enumerate(names)))
    return tuple(rows), 2*cells+1


class ChainPassageWords:
    """Every perfect selection lift of the connected chain has an affine family of budget words."""

    def __init__(self, cells, pieces, selections=None, *, decoder=None):
        if type(pieces) is not int or not 1 <= pieces <= cells:
            raise ValueError("the chunks must be nonempty")
        rows, names = unique_chain(cells)
        if decoder is None:
            decoder = GuardDecoder(guarded_three_contact_source(rows, names))
        parent, repairs = decoder.parent, decoder.repairs
        if parent.original != rows or parent.variables != names:
            raise ValueError("unexpected source for these chain cells")
        self.decoder, self.cells, self.pieces = decoder, cells, pieces
        self.bounds = tuple((cells*i)//pieces for i in range(pieces+1))
        projected = parent.lift(0, selections=selections)
        self.base = repairs.split.equal_extension(repairs.printed.lift(projected))
        guard = names + 1
        copies = parent.copies[guard]
        helpers = decoder.wires[guard]
        wire_positions = {z: i for i,z in enumerate(helpers)}
        left = {}
        for packet, ports in zip(repairs.old.packets, repairs.logical, strict=True):
            for name, _ in packet:
                i = wire_positions.get(name+1)
                if i is not None:
                    left[i] = next(port for (v,_),port in zip(packet,ports,strict=True)
                                   if v+1 == copies[i])
        self.directions = []
        for start, end in zip(self.bounds[:-1], self.bounds[1:], strict=True):
            delta = 0
            # Only x_i changes in the original triple. Its variable check stays active.
            for cell in range(start,end):
                for name in (cell+1, guard+cell+1):
                    for copy in parent.copies[name]:
                        delta |= 1 << (copy-1)
            for j in range(8*start,8*end):
                delta |= 1 << (copies[names+j]-1)
                # On an inactive clause all picks and the partial sum vanish.
                # The three slacks become the actual literal values in its flipped cell.
                desired = (0,0,0,0) + tuple(int((lit > 0) == (pos == 0))
                                            for pos,lit in enumerate(rows[j]))
                for v,value in enumerate(desired, 2*names+2+7*j):
                    for copy in parent.copies[v]:
                        if ((projected >> (copy-1)) & 1) != value:
                            delta |= 1 << (copy-1)
            moved = repairs.split.equal_extension(repairs.printed.lift(delta))
            # The local left bit uses the next master value on each of the two boundaries.
            enter = names+8*start-1
            leave = names+8*end-1
            self.directions.append(moved ^ (1 << left[enter]) ^ (1 << left[leave]))
        self.directions = tuple(self.directions)

    def word(self, chunks):
        if type(chunks) is not int or not 0 <= chunks < 1 << self.pieces:
            raise ValueError("invalid chunk word")
        word = self.base
        while chunks:
            bit = chunks & -chunks
            word ^= self.directions[bit.bit_length()-1]
            chunks ^= bit
        return word
