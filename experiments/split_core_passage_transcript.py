"""Exact conditional loss law of the native split walk at its registered clock."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil, gcd


def row_test(row):
    return (sum(1 << (abs(v)-1) for v in row),
            sum(1 << (-v-1) for v in row if v < 0))


def loss_at(tests, word):
    return sum((word & support) == corner for support, corner in tests)


class LocalKernel:
    """The 22 hidden guard/dummy bits, followed by the two currently visible pin bits."""

    def __init__(self, rows):
        self.rows = tuple(rows)
        if len(rows) != 30 or max(abs(v) for r in rows for v in r) != 24:
            raise ValueError("expected the two pins, six work clauses and 22 occurrence implications")
        self.tests = tuple(map(row_test, rows))

    def moves(self, hidden, pins):
        word = hidden | (pins << 22)
        idle = 0
        for row, (support, corner) in zip(self.rows, self.tests):
            if word & support != corner:
                idle += 3
                continue
            for v in row:
                bit = abs(v) - 1
                if bit < 22:
                    yield (1, 0), hidden ^ (1 << bit), 1
                else:
                    yield (1, 1 << (bit-22)), hidden, 1
            if len(row) == 2:
                yield (1, 0), hidden, 1
        if idle:
            yield (0, 0), hidden, idle

    def loss(self, hidden, pins):
        return loss_at(self.tests, hidden | (pins << 22))


class HiddenBlock:
    def __init__(self, kernel, initial):
        self.kernel = kernel
        self.weights = {initial: 1}

    def outcomes(self, pins):
        posterior = defaultdict(Counter)
        for hidden, mass in self.weights.items():
            for observed, new, count in self.kernel.moves(hidden, pins):
                posterior[observed][new] += mass * count
        return posterior

    def install(self, distribution):
        if not distribution:
            raise ValueError("zero-probability transcript")
        divisor = 0
        for value in distribution.values():
            divisor = gcd(divisor, value)
            if divisor == 1:
                break
        self.weights = ({x: v//divisor for x, v in distribution.items()}
                        if divisor > 1 else dict(distribution))

    def loss_counts(self, pins):
        counts = Counter()
        for hidden, weight in self.weights.items():
            counts[self.kernel.loss(hidden, pins)] += weight
        return counts


class Transcript:
    """Integer filter initialized at a supplied complete original clone word."""

    def __init__(self, model, k, initial):
        if model.work_count != 16*k or model.clones != 48*k:
            raise ValueError("expected the registered paired-expander split template")
        self.k = k
        self.pin_ids = [(model.fibers[2*i+1][0], model.fibers[2*i+2][0]) for i in range(k)]
        self.hidden_ids = [tuple(v for old in range(4*k+3*i+1, 4*k+3*i+4)
                                 for v in model.fibers[old]) for i in range(k)]
        local = {v: (i, pos+1) for i, sites in enumerate(self.hidden_ids) for pos, v in enumerate(sites)}
        if any(len(sites) != 22 for sites in self.hidden_ids):
            raise ValueError("unexpected guard occurrence counts")
        local_rows = [[] for _ in range(k)]
        self.core_rows, self.row_tags = [], []
        for row in model.effective:
            owners = {local[abs(v)][0] for v in row if abs(v) in local}
            if not owners:
                self.row_tags.append((None, len(self.core_rows)))
                self.core_rows.append(tuple(row))
                continue
            if len(owners) != 1:
                raise ValueError("auxiliary row crosses P sites")
            i = owners.pop()
            self.row_tags.append((i, len(local_rows[i])))
            packet = []
            for v in row:
                site = abs(v)
                pos = local[site][1] if site in local else 23 + self.pin_ids[i].index(site)
                packet.append(pos if v > 0 else -pos)
            local_rows[i].append(tuple(packet))
        if len(self.core_rows) != 34*k or any(rows != local_rows[0] for rows in local_rows):
            raise ValueError("unexpected core or guard row order")
        self.kernel = LocalKernel(local_rows[0])
        self.core_tests = tuple(map(row_test, self.core_rows))
        self.word = sum((initial[v-1] << (v-1)) for v in range(1, model.clones+1) if v not in local)
        self.blocks = [HiddenBlock(self.kernel, sum(initial[v-1] << j for j, v in enumerate(sites)))
                       for sites in self.hidden_ids]
        self.registered = 0

    def pins(self, i):
        return sum(((self.word >> (v-1)) & 1) << j for j, v in enumerate(self.pin_ids[i]))

    def core_step(self, row_id, slot):
        row = self.core_rows[row_id]
        support, corner = self.core_tests[row_id]
        if self.word & support != corner:
            return False
        if slot < len(row):
            self.word ^= 1 << (abs(row[slot])-1)
        self.registered += 1
        return True

    def site_step(self, i, observed, distribution):
        self.blocks[i].install(distribution)
        registered, change = observed
        if change:
            self.word ^= 1 << (self.pin_ids[i][change.bit_length()-1]-1)
        self.registered += registered

    def draw_tick(self, rng):
        ticket = rng.randrange(64*self.k)
        if ticket < len(self.core_rows):
            slot = rng.randrange(3)
            return ("core", ticket, slot, self.core_step(ticket, slot))
        i = (ticket-len(self.core_rows))//30
        outcomes = self.blocks[i].outcomes(self.pins(i))
        weights = {label: sum(dist.values()) for label, dist in outcomes.items()}
        choice = rng.randrange(sum(weights.values()))
        for label, weight in weights.items():
            if choice < weight:
                self.site_step(i, label, outcomes[label])
                return ("local", i, label)
            choice -= weight
        raise ArithmeticError("incomplete local distribution")

    def loss_counts(self, cap=None):
        base = loss_at(self.core_tests, self.word)
        result = {base: 1} if cap is None or base <= cap else {}
        total = 1
        for i, block in enumerate(self.blocks):
            local = block.loss_counts(self.pins(i))
            total *= sum(local.values())
            updated = Counter()
            for f, weight in result.items():
                for added, mass in local.items():
                    if cap is None or f+added <= cap:
                        updated[f+added] += weight*mass
            result = updated
        return result, total

    def pass_probability(self, threshold):
        counts, total = self.loss_counts(ceil(threshold)-1)
        return Fraction(sum(counts.values()), total)
