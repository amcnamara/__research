"""Print proper signed NAE rows for private share flows and check the full extensions.

Old equations are XORs of monomials given by tuples of zero-based variable
indices. A signed nonzero one-based index is a literal in the emitted rows.
"""

from dataclasses import dataclass
from itertools import combinations, product
from random import Random


def parity(values):
    result = 0
    for bit in values:
        result ^= bit
    return result


def literal(bits, site):
    return bits[abs(site)] ^ (site < 0)


def fails(row, bits):
    a, b, c = row
    return literal(bits, a) == literal(bits, b) == literal(bits, c)


def normalize(equation, n):
    terms = set()
    for monomial in equation:
        term = tuple(sorted(set(monomial)))
        if len(term) > 2 or any(i < 0 or i >= n for i in term):
            raise ValueError("expected a squarefree quadratic on the old sites")
        terms.symmetric_difference_update([term])
    return sorted(terms)


def old_loss(equations, word):
    return sum(parity(all(word[i] for i in term) for term in equation) for equation in equations)


@dataclass
class Block:
    ref: int
    terms: list
    edges: dict


class ShareFlow:
    def __init__(self, n, equations, k):
        if k < 2 or k % 2:
            raise ValueError("share count must be positive and even")
        self.n = n
        self.k = k
        self.equations = [normalize(eq, n) for eq in equations]
        self.wires = 0
        self.preliminary = []
        self.gates = []
        self.equality_helpers = []
        self.aliases = []
        self.shares = [[self.wire() for _ in range(k)] for _ in range(n)]
        self.blocks = [self.compile_block(eq) for eq in self.equations]

        used = {abs(v) for row in self.preliminary for v in row}
        for shares in self.shares:
            for site in shares:
                if site not in used:
                    alias = self.wire()
                    self.aliases.append((alias, site))
                    self.equal(alias, site)
        self.split_occurrences()
        self.marked = [[self.copies[w][0] for w in group] for group in self.shares]
        self.structural_bits = n * (k - 1) + sum(
            1 + len(b.edges) - len(b.terms) + 1 for b in self.blocks
        )
        self.fiber_exponent = self.structural_bits + len(self.equality_helpers) + len(self.links)

    def wire(self):
        self.wires += 1
        return self.wires

    def and_gate(self, x, y, ref):
        z = self.wire()
        self.gates.append((x, y, ref, z))
        self.preliminary.extend(((x, y, -z), (x, ref, -z), (y, ref, -z)))
        return z

    def xor_gate(self, x, y, ref):
        both = self.and_gate(x, y, ref)
        neither = self.and_gate(-x, -y, ref)
        return self.and_gate(-both, -neither, ref)

    def equal(self, x, y):
        helper = self.wire()
        self.equality_helpers.append(helper)
        self.preliminary.extend(((x, -y, helper), (x, -y, -helper)))

    def compile_block(self, equation):
        ref = self.wire()
        terms = []
        for monomial in equation:
            groups = [self.shares[i] for i in monomial]
            terms.extend(product(*groups))  # the empty monomial gives one empty tuple
        terms.extend([None] * max(0, max(3, self.k) - len(terms)))
        edges = {}
        incident = [[] for _ in terms]
        for i, j in combinations(range(len(terms)), 2):
            edge = self.wire()
            edges[i, j] = edge
            incident[i].append(edge)
            incident[j].append(edge)
        for term, star in zip(terms, incident):
            if term is None:
                monomial = ref
            elif not term:
                monomial = -ref
            elif len(term) == 1:
                monomial = term[0]
            else:
                monomial = self.and_gate(*term, ref)
            total = star[0]
            for edge in star[1:]:
                total = self.xor_gate(total, edge, ref)
            self.equal(total, monomial)
        return Block(ref, terms, edges)

    def split_occurrences(self):
        self.rows = []
        self.copies = [[] for _ in range(self.wires + 1)]
        self.links = []
        site = 0
        for row in self.preliminary:
            copied = []
            for v in row:
                site += 1
                self.copies[abs(v)].append(site)
                copied.append(site if v > 0 else -site)
            self.rows.append(tuple(copied))
        for group in self.copies[1:]:
            assert group
            for x, y in zip(group, group[1:]):
                site += 1
                self.links.append((x, y, site))
                self.rows.extend(((x, -y, site), (x, -y, -site)))
        self.sites = site

    def validate_rows(self):
        degree = [0] * (self.sites + 1)
        for row in self.rows:
            assert len({abs(v) for v in row}) == 3
            for v in row:
                degree[abs(v)] += 1
        assert min(degree[1:]) >= 1 and max(degree) <= 5
        return max(degree)

    def extend(self, old, seed, *, allow_defects=False):
        if len(old) != self.n or len(seed) != self.fiber_exponent:
            raise ValueError("wrong old word or seed length")
        tape = iter(seed)
        bits = bytearray(self.wires + 1)
        for x, group in zip(old, self.shares):
            for site in group[:-1]:
                bits[site] = next(tape)
            bits[group[-1]] = x ^ parity(bits[w] for w in group[:-1])
        for block in self.blocks:
            ref = bits[block.ref] = next(tape)
            residual = [0 if t is None else int(all(bits[v] ^ ref for v in t)) for t in block.terms]
            for (i, j), site in block.edges.items():
                if i:
                    bit = next(tape)
                    bits[site] = bit ^ ref
                    residual[i] ^= bit
                    residual[j] ^= bit
            for j in range(1, len(residual)):
                bits[block.edges[0, j]] = residual[j] ^ ref
                residual[0] ^= residual[j]
            if residual[0] and not allow_defects:
                raise ValueError("old equation has odd syndrome")
        for a, b, ref, out in self.gates:
            r = bits[ref]
            bits[out] = r ^ ((literal(bits, a) ^ r) & (literal(bits, b) ^ r))
        for alias, source in self.aliases:
            bits[alias] = bits[source]
        for h in self.equality_helpers:
            bits[h] = next(tape)
        word = bytearray(self.sites + 1)
        for v, group in enumerate(self.copies):
            for s in group:
                word[s] = bits[v]
        for _, _, h in self.links:
            word[h] = next(tape)
        assert next(tape, None) is None
        return word

    def decode(self, word):
        return tuple(parity(word[s] for s in group) for group in self.marked)

    def recover_seed(self, word):
        bits = bytearray([0] + [word[group[0]] for group in self.copies[1:]])
        tape = bytearray(bits[v] for group in self.shares for v in group[:-1])
        for b in self.blocks:
            tape.append(bits[b.ref])
            for (i, _), wire in b.edges.items():
                if i:
                    tape.append(bits[wire] ^ bits[b.ref])
        tape.extend(bits[h] for h in self.equality_helpers)
        tape.extend(word[h] for _, _, h in self.links)
        return tape


def random_seed(rng, system):
    return bytes(v & 1 for v in rng.randbytes(system.fiber_exponent))


def exercise(system, witnesses, rng, samples):
    assert system.validate_rows() == 5
    # Independently count the root-pivot-free edge coordinates on each clique.
    exponent = (system.k - 1) * system.n + len(system.blocks)
    exponent += sum((len(b.terms) - 1) * (len(b.terms) - 2) // 2 for b in system.blocks)
    exponent += len(system.equality_helpers) + sum(len(g) - 1 for g in system.copies[1:])
    assert exponent == system.fiber_exponent
    for old in witnesses:
        for _ in range(samples):
            seed = random_seed(rng, system)
            word = system.extend(old, seed)
            assert all(not fails(row, word) for row in system.rows)
            assert system.decode(word) == tuple(old)
            assert system.recover_seed(word) == seed
            assert system.extend(system.decode(word), system.recover_seed(word)) == word
    return system.sites, len(system.rows), exponent


def exact_singletons():
    system = ShareFlow(2, [[(0,), (1,)]], 2)
    system.validate_rows()
    histograms = []
    for old in [(0, 0), (1, 1)]:
        counts = [0] * (system.sites + 1)
        for start in product((0, 1), repeat=system.structural_bits):
            # Each native site is a function of the structural tape OR one fair
            # helper. Sharing this last fair coin is exact for singleton tables.
            for fair in (0, 1):
                seed = bytes(start) + bytes([fair]) * (system.fiber_exponent - len(start))
                word = system.extend(old, seed)
                assert all(not fails(row, word) for row in system.rows)
                for v in range(1, system.sites + 1):
                    counts[v] += word[v]
                assert parity(word[v] for v in system.marked[0]) == old[0]
        histograms.append(counts)
    assert histograms[0] == histograms[1]
    return system.sites, 2 ** (system.structural_bits + 1)


def contradictory_control(rng):
    system = ShareFlow(1, [[(0,)], [(), (0,)]], 2)
    system.validate_rows()
    compatible_contexts = 0
    for shares in product((0, 1), repeat=2):
        for refs in product((0, 1), repeat=2):
            possible = []
            for b, r in zip(system.blocks, refs):
                assert len(b.terms) == 3
                values = dict(zip(system.shares[0], shares))
                rhs = [0 if t is None else int(all(values[v] ^ r for v in t)) for t in b.terms]
                count = 0
                for edge_values in product((0, 1), repeat=3):
                    syndrome = [0, 0, 0]
                    for (i, j), bit in zip(b.edges, edge_values):
                        syndrome[i] ^= bit
                        syndrome[j] ^= bit
                    count += syndrome == rhs
                possible.append(count)
            assert sorted(possible) == [0, 2]
            compatible_contexts += all(possible)
    assert compatible_contexts == 0
    for old in [(0,), (1,)]:
        seed = random_seed(rng, system)
        try:
            system.extend(old, seed)
        except ValueError as exc:
            assert 'odd syndrome' in str(exc)
        else:
            raise AssertionError("contradictory source accepted")
        word = system.extend(old, seed, allow_defects=True)
        assert sum(fails(row, word) for row in system.rows) == 1
        assert system.decode(word) == old
    return 16


def trigger_control(rng):
    # One old input x, a switch, a flag, and five rewards. YES tests F(x)=x.
    totals = []
    for yes in (False, True):
        flag = [(2,), (0, 1)] if yes else [(2,)]
        rewards = [[(j,), (2, j)] for j in range(3, 8)]
        system = ShareFlow(8, [flag, *rewards], 2)
        solutions = [w for w in product((0, 1), repeat=8) if not old_loss(system.equations, w)]
        exercise(system, [solutions[0], solutions[-1]], rng, 1)
        signed = sum((-1) ** w[2] for w in solutions)
        totals.append((len(solutions), signed))
    assert totals == [(4, 4), (35, -29)]
    return totals


def main():
    rng = Random(172841)
    for k in (2, 4, 6):
        # Use an AND equation, a constant term, and an unused old site with marks.
        # k=6 uses a linear gate to keep the physical run small.
        terms = [(2,), (0, 1)] if k != 6 else [(), (0,), (1,)]
        system = ShareFlow(4, [terms], k)
        words = [w for w in product((0, 1), repeat=4) if not old_loss(system.equations, w)]
        sites, rows, exponent = exercise(system, words, rng, 2)
        print(f"k={k}: {sites} sites, {rows} proper rows, degree 5, {len(words)} fibers of size 2^{exponent}")
    sites, tapes = exact_singletons()
    print(f"{sites} exact singleton tables agree across both old parities ({tapes} marginal tapes per fiber)")
    contexts = contradictory_control(rng)
    print(f"contradictory source has no valid flow in {contexts} exhaustive share/reference contexts; one printed failure attained")
    totals = trigger_control(rng)
    print(f"uniform marked products on switch-reward fixtures: {totals[0][1]}/{totals[0][0]} and {totals[1][1]}/{totals[1][0]}")


if __name__ == "__main__":
    main()
