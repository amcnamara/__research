"""Unconditioned five-row prints for a public affine family of realizable matching lists."""

from fractions import Fraction
from random import SystemRandom

from affine_product_side_search import bit_rank
from native_collision_penalties import parity_orbit
from parity_scores_at_five_row_junctions import COLD, thermal_table
from winding_at_signed_five_row_junctions import complete_source_word


def reduce_pair(mask, label, pivots):
    """Reduce a mask and carry its affine label or its row combination along."""
    while mask and (pivot := mask.bit_length()-1) in pivots:
        other, value = pivots[pivot]
        mask ^= other
        label ^= value
    return mask, label


def check_matching_forms(scopes, forms, origin):
    by_site = {}
    for i, (scope, form) in enumerate(zip(scopes, forms, strict=True)):
        label = (form << 1) | (origin >> i & 1)
        if label:
            for site in scope:
                active = by_site.setdefault(site, [])
                if active and (len(active) > 1 or active[0] ^ label != 1):
                    raise ValueError("two incident error coordinates can be one together")
                active.append(label)


def systematic_forms(forms):
    """Use the first independent forms as selector coordinates."""
    pivots, basis = {}, []
    for form in forms:
        residual, combo = reduce_pair(form, 0, pivots)
        if residual:
            pivots[residual.bit_length()-1] = residual, combo ^ (1 << len(basis))
            basis.append(form)
    coordinates = [reduce_pair(form, 0, pivots)[1] for form in forms]
    return tuple(basis), coordinates


class AffineMatchingPrint:
    """Error lists use bit i for original row i. All signed names are one-based.

    The raw assembly also works on other proper sources. Preservation of the
    original conditioned measure uses flat original weight on the supplied family.
    """

    def __init__(self, clauses, origin, directions=(), precision_bits=0, *, mode="auto"):
        self.base = tuple(tuple(row) for row in clauses)
        if not self.base or any(len(row) != 3 or any(type(v) is not int or v == 0 for v in row)
                                or len({abs(v) for v in row}) != 3 for row in self.base):
            raise ValueError("expected a nonempty list of signed proper ternaries")
        if type(precision_bits) is not int or precision_bits < 0 or mode not in ("auto", "selector", "constants"):
            raise ValueError("invalid precision or assembly mode")
        directions = tuple(directions)
        s = len(self.base)
        if any(type(v) is not int or v < 0 or v.bit_length() > s for v in (origin, *directions)):
            raise ValueError("a list mask lies outside the original rows")
        if len(bit_rank(directions)) != len(directions):
            raise ValueError("the list parametrization must be injective")
        scopes = [tuple(map(abs, row)) for row in self.base]
        self.old_names = tuple(sorted({v for scope in scopes for v in scope}))
        positions = {v: i for i, v in enumerate(self.old_names)}
        raw_masks = [sum(1 << positions[v] for v in scope) for scope in scopes]
        forms = [sum(((col >> i) & 1) << j for j, col in enumerate(directions)) for i in range(s)]
        signs = [1 ^ (sum(v < 0 for v in row) & 1) ^ (origin >> i & 1)
                 for i, row in enumerate(self.base)]
        check_matching_forms(scopes, forms, origin)
        retained, pivots = [], {}
        for i in sorted(range(s), key=lambda j: forms[j].bit_count()):
            mask, label = reduce_pair(raw_masks[i], (forms[i] << 1) | signs[i], pivots)
            if mask:
                retained.append(i)
                pivots[mask.bit_length()-1] = mask, label
            elif label:
                raise ValueError("some supplied selector has no raw realization")
        self.raw_rank = len(retained)
        constants = [i for i in retained if not forms[i]]
        self.constant_rank = len(constants)
        sufficient = self.raw_rank - self.constant_rank == len(directions)
        if mode == "constants" and not sufficient:
            raise ValueError("constant coordinates admit additional lists")
        self.uses_selectors = mode == "selector" or not sufficient
        self.row_indices = tuple(retained if self.uses_selectors else constants)
        self.selector_basis, moving = systematic_forms([forms[i] for i in self.row_indices])
        self.selectors = tuple(range(self.old_names[-1]+1, self.old_names[-1]+1+len(self.selector_basis)))

        fresh = self.old_names[-1] + len(self.selectors) + 1
        self.chains, self.checks = [], []
        self.raw_pivots = {}
        for row_number, (i, form) in enumerate(zip(self.row_indices, moving, strict=True)):
            leaves = list(scopes[i]) + [v for j, v in enumerate(self.selectors) if form >> j & 1]
            start = len(self.checks)
            left = leaves[0]
            for right in leaves[1:-2]:
                self.checks.append(((left, right, fresh), 0))
                left, fresh = fresh, fresh+1
            self.checks.append(((left, *leaves[-2:]), signs[i]))
            self.chains.append((start, len(self.checks), form, signs[i]))
            mask, combo = reduce_pair(raw_masks[i], 1 << row_number, self.raw_pivots)
            self.raw_pivots[mask.bit_length()-1] = mask, combo
        self.anchor = fresh
        self.pivot_mask = sum(1 << i for i in self.raw_pivots)
        self.kernel_dimension = len(self.old_names) - len(self.row_indices) + len(self.selectors)
        m = len(self.checks)
        self.repeats = max(1, (m.bit_length()+precision_bits+251)//252)
        self.row_count = 8*s + 4*self.repeats*m

    def rows(self):
        """The original clauses keep their order and their private blocks come first."""
        yield from self.base
        for row in self.base:
            scope = tuple(map(abs, row))
            for parity in (0, 1):
                for clause in parity_orbit(scope, parity):
                    if clause != row:
                        yield clause
        for scope, bit in self.checks:
            orbit = tuple(parity_orbit(scope, bit))
            for _ in range(self.repeats):
                yield from orbit

    def fill(self, flags, selector, fair_bits):
        """A uniform kernel draw results from independent fair_bits at the free positions."""
        if not 0 <= flags < 1 << len(self.checks) or not 0 <= selector < 1 << len(self.selectors):
            raise ValueError("a flag or selector lies outside its register")
        if not 0 <= fair_bits < 1 << len(self.old_names):
            raise ValueError("the fair raw word lies outside its register")
        wanted = 0
        for j, (start, end, form, sign) in enumerate(self.chains):
            local = flags >> start & ((1 << (end-start))-1)
            bit = sign ^ ((local.bit_count() + (selector & form).bit_count()) & 1)
            wanted |= bit << j
        word = fair_bits & ~self.pivot_mask
        for pivot, (row, combo) in sorted(self.raw_pivots.items()):
            bit = ((row & word).bit_count() + (combo & wanted).bit_count()) & 1
            word |= bit << pivot
        values = {v: word >> i & 1 for i, v in enumerate(self.old_names)}
        values.update({v: selector >> i & 1 for i, v in enumerate(self.selectors)})
        for start, end, _, _ in self.chains:
            for j in range(start, end-1):
                (left, right, internal), _ = self.checks[j]
                values[internal] = values[left] ^ values[right] ^ (flags >> j & 1)
        return values

    def factors(self, decorated, t=COLD):
        h = thermal_table(decorated, t)
        even, odd = h[0]*h[2]**3, h[1]**3*h[3]
        return even*odd, odd**self.repeats, (even/odd)**self.repeats

    def partition(self, decorated, t=COLD):
        orbit, high, odds = self.factors(decorated, t)
        power = self.row_count + 1 + self.kernel_dimension
        return (1 << power)*orbit**len(self.base)*(high*(1+odds))**len(self.checks)

    def draw_raw(self, decorated, rng, t=COLD):
        odds = self.factors(decorated, t)[2]
        p = odds / (1+odds)
        flags = sum((rng.randrange(p.denominator) < p.numerator) << i for i in range(len(self.checks)))
        return self.fill(flags, rng.getrandbits(len(self.selectors)), rng.getrandbits(len(self.old_names)))

    def draw(self, decorated, rng=None, t=COLD):
        rng = SystemRandom() if rng is None else rng
        values = self.draw_raw(decorated, rng, t)
        return complete_source_word(tuple(self.rows()), decorated, Fraction(t), values, rng)

    def project(self, word, decorated):
        """Keep the original names, common anchor and every original private letter."""
        old_anchor = self.old_names[-1]+1
        result = {v: word[v] for v in self.old_names}
        for i in range(1 + (13 if decorated else 10)*len(self.base)):
            result[old_anchor+i] = word[self.anchor+i]
        return result
