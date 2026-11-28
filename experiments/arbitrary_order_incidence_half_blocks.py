"""Check half-clamped source blocks against literal shuffled physical controls."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod

from check_padded_xor_physical_completion import fixture
from check_physical_gate_graph import holds
from check_physical_xor_parent_law import native_term
from interior_selector_marginal import W, private
from two_block_raw_spin_search import private_ports


BITS = (0, 1)


@cache
def opening(control, following, probe, next_probe, marks_demand, spacer):
    """Contraction of one open spacer between two otherwise closed letters."""
    matrix = native_term(control, probe, marks_demand, spacer, "open")
    mass = sum(map(sum, private(control, probe)))
    following_rows = [sum(row) for row in private(following, next_probe)]
    return Fraction(sum(matrix[u][v]*following_rows[v] for u, v in product(range(3), repeat=2)),
                    (W**(spacer+1)-1)*mass*sum(following_rows))


class LiteralRing:
    """Sum each distinct private Boolean directly from its signed printed rows."""

    def __init__(self, rows, raw_ids):
        self.rows = rows
        self.raw = set(raw_ids)
        self.length = len(rows)
        binaries = {tuple(sorted(row)) for row in rows if len(row) == 2}
        self.selectors = sorted({abs(v) for a, b in binaries if (-b, -a) in binaries for v in (a, b)})
        selected = set(self.selectors)
        groups = {}
        self.site = {}
        for j, row in enumerate(rows):
            names = {abs(v) for v in row}
            work = names - self.raw - selected
            assert len(work) <= 1
            # Negative keys label rows without a private work bit.
            g = next(iter(work), -j-1)
            groups.setdefault(g, []).append(j)
            self.site[j] = g
        self.groups = groups
        self.variables = {g: sorted({abs(v) for j in positions for v in rows[j]} - {g})
                          for g, positions in groups.items()}

    @cache
    def work_table(self, group, external):
        bits = dict(zip(self.variables[group], external))
        options = []
        for work in BITS if group > 0 else (0,):
            bits[group] = work
            controls = {j: holds(self.rows[j], bits) for j in self.groups[group]}
            # Use unnormalized sums of the actual private transfer matrix.
            mass = prod((3*W if len(self.rows[j]) == 1 else 5*W-2*(1-c)) for j, c in controls.items())
            options.append((controls, mass))
        return options

    def coefficient(self, raw, phase, flipped, mark, demand_after, spacer):
        bits = raw | {t: phase ^ (i in flipped) for i, t in enumerate(self.selectors)}
        tables = {g: self.work_table(g, tuple(bits[v] for v in self.variables[g])) for g in self.groups}
        closed = prod(sum(mass for _, mass in options) for options in tables.values())
        if mark is None:
            return closed
        following = (mark+1) % self.length
        first_group, next_group = self.site[mark], self.site[following]
        wanted = tuple(dict.fromkeys((first_group, next_group)))
        total = Fraction(0)
        for choices in product(*(tables[g] for g in wanted)):
            chosen = dict(zip(wanted, choices))
            first = chosen[first_group][0][mark]
            second = chosen[next_group][0][following]
            total += prod(mass for _, mass in choices)*opening(
                first, second, len(self.rows[mark]) == 1, len(self.rows[following]) == 1,
                mark == demand_after, spacer)
        return closed*total/prod(sum(mass for _, mass in tables[g]) for g in wanted)


def checks(order):
    from dispersed_incidence_blocks import decode_incidence_blocks

    old, _ = private_ports(((1, -2, 3), (-1, 3, -2)), 3)
    ternary = [tuple(row) if len(row) == 3 else (*row, row[-1]) for row in old]
    rows, _, raw, _ = fixture(ternary, [], 1, 1, order)
    literal = LiteralRing(rows, raw)
    centers, ports = raw[:3], raw[3:]
    # Put the exceptional demand between two genuinely scattered gate groups.
    mark = next(j for j in range(len(rows)-1) if len(rows[j]) == len(rows[j+1]) == 3
                and literal.site[j] != literal.site[j+1])
    counts = [0]*5
    for free, given in (([ports[:3], ports[3:]], centers), ([[c] for c in centers], ports)):
        for extra in (False, True):
            pins = {v: i % 2 for i, v in enumerate(given)}
            if extra:
                pins[free[0][-1]] = 1
            stage = decode_incidence_blocks(rows, pins, free, 2, mark, demand_step=0).stage
            ring = stage.base
            assert ring.n == len(literal.selectors)
            blocks = [tuple(v for v in block if v not in pins) for block in free]
            blocks = [block for block in blocks if block]
            sites = sum((list(block) for block in blocks), [])
            words = list(product(BITS, repeat=len(sites)))
            raw_words = [pins | dict(zip(sites, w)) for w in words]
            one = next(v for v in range(ring.n) if v not in stage.port(ring.n+mark))
            marks = [(frozenset(), None), (frozenset({one}), None),
                     (frozenset(), mark), (frozenset({one}), mark)]
            # Use two raw pins read by separate selectors of one free triple.
            # This deliberately removes the clique that the new construction adds.
            if any(len(block) >= 2 for block in blocks):
                selector_for = {v: literal.selectors.index(next(x for x in row if x > 0))
                                for row in rows if len(row) == 2 for v in sites if -v in row}
                pairs = (pair for block in blocks for pair in combinations(map(selector_for.get, block), 2))
                i, j = next((u, v) for u, v in pairs if v not in ring.ports[u])
                assert j in stage.port(i)
                shared = [(frozenset({i}), None), (frozenset({j}), None),
                          (frozenset({i, j}), None)]
                marks.extend(shared)
            else:
                shared = []
            found_dependence = False
            for phase in BITS:
                data = {}
                for flipped, opened in marks:
                    masses = [literal.coefficient(word, phase, flipped, opened, mark, 2)
                              for word in raw_words]
                    total = sum(masses)
                    data[flipped, opened] = total
                    support = flipped if opened is None else flipped | {ring.n+opened}
                    assert stage.reference(phase)*stage.activity(phase, support) == total
                    counts[0] += 1
                    counts[1] += len(raw_words)
                    if not support:
                        factor = Fraction(1)
                        for block in blocks:
                            choices = [mass for word, mass in zip(raw_words, masses)
                                       if not any(word[v] for v in set(sites)-set(block))]
                            factor *= Fraction(sum(choices), masses[0])
                        assert total == masses[0]*factor
                        counts[2] += 1
                empty, first, second, both = (data[s] for s in marks[:4])
                assert both*empty == first*second
                counts[3] += 1
                if shared:
                    left, right, joined = (data[s] for s in shared)
                    found_dependence |= joined*empty != left*right
            if shared:
                assert found_dependence
                counts[4] += 1
    return counts


if __name__ == "__main__":
    marks, words, refs, splits, dependencies = map(sum, zip(*(checks(seed) for seed in (9641, 12773))))
    print(f"{marks} printed activity coefficients over {words} raw-word cells; {refs} product "
          f"references, {splits} disconnected factorizations and {dependencies} shared-block dependencies.")
