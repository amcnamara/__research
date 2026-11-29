"""Count and draw four-row matching explanations under XOR evidence."""

from affine_product_side_search import solve_rows
from matching_offsets_on_four_lift_components import MatchingOffsets, parity


def _reduce(mask, pivots):
    for pivot in sorted(pivots, reverse=True):
        if mask & (1 << pivot):
            mask ^= pivots[pivot]
    return mask


def _address_bank(planes):
    """Find a minimum-rank subspace meeting each two-dimensional address space."""
    planes = tuple(sorted(set(planes)))
    def search(budget):
        stack = [({}, ())]
        while stack:
            pivots, chosen = stack.pop()
            unseen = next((plane for plane in planes
                           if all(_reduce(f, pivots) for f in plane)), None)
            if unseen is None:
                return chosen
            if len(chosen) < budget:
                for form in reversed(unseen):
                    reduced = _reduce(form, pivots)
                    updated = pivots.copy()
                    updated[reduced.bit_length()-1] = reduced
                    stack.append((updated, chosen + (form,)))
        return None
    for budget in range(len(planes)+1):
        result = search(budget)
        if result is not None:
            return result
    raise ArithmeticError("failed to split the finite address spaces")


class ExplanationCharts:
    """Uniform raw words with site-disjoint parity errors, for a given fiber pairing.

    Each evidence row is (physical names, zero-based clause indices, requested XOR).
    It constrains the XOR of those raw bits and actual parity-error indicators.
    """

    def __init__(self, received, evidence=()):
        self.received = received
        self.raw_count = self.list_count = self.split_rank = 0
        self._charts = []
        n = len(received.names)
        bits = [1 << i for i in range(n)]
        named = dict(zip(received.names, bits))
        raw_rows = [received._equation(i, (), bits) for i in range(received.size)]
        tests = []
        for names, indices, expected in evidence:
            if expected not in (0, 1):
                raise ValueError("an evidence value must be a bit")
            mask, rhs = 0, expected
            for name in names:
                mask ^= named[name]
            for i in indices:
                if not isinstance(i, int) or not 0 <= i < len(raw_rows):
                    raise ValueError("an evidence index is outside the signed rows")
                a, b = raw_rows[i]
                mask ^= a
                rhs ^= b
            tests.append((mask, rhs))
        try:
            local = MatchingOffsets(received)
        except ValueError:
            # The structural input was checked by ReceivedFourLift. Conflicting
            # local equations or three odd groups on a single fiber imply zero mass.
            return

        groups = local.constants.keys()
        origin = {g: local.address(g, local.origin) for g in groups}
        address_forms = {}
        planes = []
        for g in groups:
            columns = [local.address(g, local.origin ^ v) ^ origin[g] for v in local.directions]
            forms = tuple(sum(((c >> pos) & 1) << j for j, c in enumerate(columns))
                          for pos in range(3))
            address_forms[g] = forms
            if all(forms) and len(set(forms)) == 3:
                planes.append(tuple(sorted(forms)))
        bank = _address_bank(planes)
        self.split_rank = len(bank)
        dim = len(local.directions)
        _, bank_kernel = solve_rows(((m, 0) for m in bank), dim)
        def change(forms, direction):
            return sum(parity(form & direction) << j for j, form in enumerate(forms))
        remaining = {}
        for g, forms in address_forms.items():
            changes = {change(forms, v) for v in bank_kernel if v} - {0}
            if len(changes) > 1:
                raise ArithmeticError("an address still spans a plane")
            remaining[g] = next(iter(changes), 0)

        differences = [named[a] ^ named[b] for a, b in received.fibers]
        constraints = tests.copy()
        for mask, rhs in local.matching:
            row = 0
            for f, raw in enumerate(differences):
                if mask & (1 << f):
                    row ^= raw
            constraints.append((row, rhs))
        for branch in range(1 << self.split_rank):
            coordinates, _ = solve_rows(((m, (branch >> j) & 1) for j, m in enumerate(bank)), dim)
            allowed = {}
            for g, forms in address_forms.items():
                first = origin[g] ^ change(forms, coordinates)
                allowed[g] = (first, first ^ remaining[g])
            equations = constraints.copy()
            for i, (g, t) in enumerate(zip(received.group_ids, received.patterns)):
                if g not in allowed or t not in allowed[g]:
                    equations.append(raw_rows[i])
            solution = solve_rows(equations, n)
            if solution is not None:
                word, directions = solution
                directions = tuple(filter(None, directions))
                self._charts.append((word, directions))
                self.raw_count += 1 << len(directions)

        # All admissible words with one given discrepancy vector are a coset
        # of the same kernel, including when evidence mixes raw and error bits.
        system = ((m, 0) for m, _ in raw_rows + tests)
        _, kernel = solve_rows(system, n)
        multiplicity = 1 << sum(bool(v) for v in kernel)
        self.list_count, remainder = divmod(self.raw_count, multiplicity)
        if remainder:
            raise ArithmeticError("raw count is incompatible with the fixed-list multiplicity")

    def word_at(self, index):
        """Unrank a compatible raw word and its actual error list."""
        if not 0 <= index < self.raw_count:
            raise IndexError("word index outside the compatible set")
        for origin, directions in self._charts:
            size = 1 << len(directions)
            if index < size:
                word = origin
                for j, v in enumerate(directions):
                    if index & (1 << j):
                        word ^= v
                _, errors = self.received.evaluate(word)
                return {name: (word >> i) & 1 for i, name in enumerate(self.received.names)}, errors
            index -= size

    def draw(self, rng):
        if not self.raw_count:
            raise ValueError("no compatible matching explanation")
        return self.word_at(rng.randrange(self.raw_count))
