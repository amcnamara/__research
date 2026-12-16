"""Executable controls for the single frozen-column test.

This instantiates the bit and line semantics, not a multitape compiler.
The short program tags stand for the parity clock and the two tests.
All lengths include unary times, doubled inputs and both headers.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from check_padded_clock_diagonals import enc, head, integer, parse, take

CLOCK, MAIN, DEFECT = "1001", "11110", "10111"
HEADER = head(CLOCK, 1)


def force():
    """Try all joint responses on three main and three lower words."""
    stats = Counter()
    for certs in combinations(product(range(3), range(1, 8)), 2):
        for prediction, replies, true_defects in product(range(8), repeat=3):
            honest = [(i, mask) for i, mask in certs if not mask & true_defects]
            if any(prediction >> i & 1 for i, _ in honest):
                continue  # the terminal rule would be unsound
            passed = [(i, mask) for i, mask in certs if not mask & replies]
            main_truth = 7 if passed else 0
            main_errors = main_truth ^ prediction
            lower_errors = true_defects ^ replies
            # Given a good circuit no search for an accepting path is needed.
            for i, mask in honest:
                if mask & replies:
                    assert mask & replies & lower_errors
                else:
                    assert main_errors >> i & 1
            if prediction:
                if not passed:
                    assert prediction & main_errors
                for i, mask in passed:
                    # An accepted false certificate already locates a
                    # lower-word error. A valid certificate selects i.
                    assert mask & true_defects & lower_errors or (
                        (i, mask) in honest and main_errors >> i & 1)
            if prediction or honest:
                assert main_errors or lower_errors
                stats["both" if main_errors and lower_errors else
                      "main" if main_errors else "shorter"] += 1
            elif not main_errors and not lower_errors:
                stats["no trigger and all agree"] += 1
    assert len(stats) == 4
    print("joint bit laws", dict(stats))


def xor_bits(word):
    return word.count("1") % 2


@dataclass(frozen=True)
class Family:
    prefix: str
    data: int
    suffix: int
    exponent: int

    @property
    def raw(self):
        return len(self.prefix) + 2 * self.data + self.suffix

    @property
    def N(self):
        return self.raw ** self.exponent

    @property
    def begin(self):
        return self.N - self.suffix - 2 * self.data

    @property
    def last(self):
        # Lines 1,...,last consume each known cell, or two repeated cells.
        return self.N - self.data

    def verdict(self):
        return (xor_bits(HEADER + self.prefix) + self.suffix) % 2

    def known(self, n):
        """Parity of the first n input cells with all repeated entries zero."""
        assert 0 <= n <= self.N
        up_to = max(0, n - (self.N - self.raw))
        return (xor_bits(HEADER[:n]) + xor_bits(self.prefix[:up_to])
                + max(0, n - (self.N - self.suffix))) % 2

    def check(self, rho, machine):
        assert len(rho) == self.data
        payload = self.prefix + rho + rho + "1" * self.suffix
        tag, rest = take(payload)
        z, unary = take(rest)
        assert tag == machine and z.endswith(rho + rho)
        assert unary == "1" * self.suffix and self.suffix > 0
        gap = self.N - len(HEADER) - self.raw
        assert gap >= 0 and len(HEADER) + gap + len(payload) == self.N
        assert parse(HEADER)[0] == HEADER
        assert self.raw ** self.exponent <= self.N < (self.raw + 1) ** self.exponent
        assert xor_bits(HEADER + payload) == self.verdict()


def instance(tag, length, info, n, exponent, parity):
    """One ignored bit selects the answer of the ordinary parity machine."""
    for bit in "01":
        prefix = enc(tag) + "1" * (len(info) + 1 + 2 * n) + "0" + info + bit
        result = Family(prefix, n, length - len(prefix) - 2 * n, exponent)
        assert result.raw == length and result.suffix > 0
        if result.verdict() == parity:
            return result
    raise AssertionError("no parity bit")


def add(*rows):
    names, rhs = set(), 0
    for variables, value in rows:
        names.symmetric_difference_update(variables)
        rhs ^= value
    return frozenset(names), rhs


def state(j, value=0):
    # Nonnegative names are accumulator states, negative names input bits.
    return frozenset([j]), value


def step(f, j):
    assert 0 <= j < f.N
    if f.begin <= j < f.begin + 2 * f.data:
        bit = state(-1 - ((j - f.begin) % f.data))
    else:
        bit = frozenset(), f.known(j + 1) ^ f.known(j)
    return add(state(j), state(j + 1), bit)


def indexed(f, line, damage=-1):
    """A symbolic line selector. Long zero and one intervals use arithmetic."""
    assert 0 <= line <= f.last
    altered = int(damage == line)
    if line <= f.begin:
        return state(line, f.known(line) ^ altered)
    if line <= f.begin + f.data:
        return add(state(line), state(line + f.data), state(
            f.begin + f.data, f.known(f.begin) ^ altered))
    j = line + f.data
    return state(j, f.known(j) ^ altered)


def defect(f, line, damage=-1):
    current = indexed(f, line, damage)
    if not line:
        return current != state(0)
    if line == f.last and current != state(f.N, 0):
        return True
    previous = indexed(f, line - 1, damage)
    if f.begin < line <= f.begin + f.data:
        expected = add(previous, step(f, line - 1), step(f, line - 1 + f.data))
    else:
        cell = line - 1 if line <= f.begin else line - 1 + f.data
        expected = add(previous, step(f, cell))
    return current != expected


def representatives(f, damage):
    """Cover every change and both parities on homogeneous intervals.

    On a fixed transition the old and new indices differ by one.
    Paired steps have a fixed offset f.data and one shared input index.
    Away from seams the names are translations, the comparisons the same.
    """
    ranges = [0, len(HEADER), f.N - f.raw, f.begin,
              f.begin + f.data, f.last, damage, damage + 1]
    return sorted({a + delta for a in ranges for delta in range(-3, 4)
                   if 0 <= a + delta <= f.last}
                  | set(range(len(HEADER) + 1))
                  | set(range(f.N - f.raw, f.begin + 1)))


def paired():
    probes = 0
    words = 0
    endings = Counter()
    for exponent, n, tag in product((8, 11), (1, 4, 8, 128), (0, 1)):
        m = 2048
        prefix = enc(MAIN) + integer(m) + integer(n) + str(tag)
        f = instance(MAIN, m, prefix, n, exponent, 0)
        data = (range(1 << n) if n <= 8 else
                (0, (1 << n) - 1, 1 << (n // 2), 0x834b9))
        for value in data:
            f.check(format(value, f"0{n}b"), MAIN)
            words += 1
        for damage in (-1, 0, len(HEADER), f.begin, f.begin + n,
                       f.begin + n // 2, f.last - 2, f.last, f.N // 2):
            lines = representatives(f, damage)
            faults = [j for j in lines if defect(f, j, damage)]
            probes += len(lines)
            expected = ([] if damage < 0 else
                        [damage] if damage == f.last else [damage, damage + 1])
            assert faults == expected
            info = integer(m) + integer(n) + str(tag) + integer(damage + 2)
            g = instance(DEFECT, 768, info, 0, exponent, tag)
            g.check("", DEFECT)
            assert g.N < f.N
            # A valid proof must expose an actual error, even if the
            # shorter oracle simulation reports a nonexistent fault.
            if damage < 0:
                if g.verdict():
                    assert not faults
                    endings["shorter"] += 1
                else:
                    assert f.verdict() == 0
                    endings["main"] += 1
            # Existentially selecting only one line is unsound.
            if faults:
                assert any(not defect(f, j, damage) for j in lines)
        assert f.verdict() == 0
        wrong = instance(MAIN, m, prefix, n, exponent, 1)
        assert defect(wrong, wrong.last)
    print("short tags", words, "main words,", probes, "line checks,", dict(endings))


def unrolled():
    """Use a smaller exponent for an explicit every-cell comparator."""
    f = instance(MAIN, 80, enc(MAIN), 4, 2, 0)
    assert not any(defect(f, j) for j in range(f.last + 1))
    for damage in (0, f.begin - 2, f.begin + 1, f.begin + f.data, f.last):
        bad = {j for j in range(f.last + 1) if defect(f, j, damage)}
        assert bad == {j for j in (damage, damage + 1) if j <= f.last}
    runs = 0
    for bits in product("01", repeat=f.data):
        data = "".join(bits)
        word = HEADER + "0" * (f.N - f.raw - len(HEADER)) + f.prefix + (
            2 * data + "1" * f.suffix)
        assert len(word) == f.N
        parity = {0: 0} | {-1 - j: int(v) for j, v in enumerate(bits)}
        for j, cell in enumerate(word):
            parity[j + 1] = parity[j] ^ int(cell)
        for j in range(f.last + 1):
            left, right = indexed(f, j)
            assert sum(parity[u] for u in left) % 2 == right
        assert not parity[f.N]
        runs += 1
    print("smaller exponent full words", runs, "cells per word", f.N)


def decision_tree(b, advice):
    """One arbitrary adaptive scheme. Return the number of correct data."""
    width = 4 * b
    size = 2 * b * width
    rng = Random(2**b + advice)
    plans = [[rng.randrange(2 * size) for _ in range(2**b - 1)]
             for _ in range(2 * b)]
    leaves = [[rng.randrange(2) for _ in range(2**b)] for _ in range(2 * b)]

    def walk(j, node, data, before):
        if node >= 2**b:
            value = leaves[j][node - 2**b]
            if j + 1 < 2 * b:
                return walk(j + 1, 1, data, before + [value])
            full = 0
            count = 1
            for block, (a, z) in enumerate(zip([0] + before, before + [value])):
                unknown = width
                needed = a ^ z
                for t in range(block * width, (block + 1) * width):
                    if t in data:
                        unknown -= 1
                        needed ^= data[t]
                if not unknown:
                    full += 1
                    if needed:
                        return 0
                else:
                    count <<= unknown - 1
            assert full <= b // 2
            return count
        bit = plans[j][node - 1] % size
        if bit in data:
            return walk(j, node * 2 + data[bit], data, before)
        return sum(walk(j, node * 2 + v, data | {bit: v}, before) for v in (0, 1))

    successful = walk(0, 1, {}, [])
    if b == 1:
        direct = 0
        for x in range(2**size):
            for j in range(2 * b):
                bit = plans[j][0] % size
                if leaves[j][(x >> bit) & 1] != (
                        x & ((1 << (width * (j + 1))) - 1)).bit_count() % 2:
                    break
            else:
                direct += 1
        assert successful == direct
    assert successful <= 1 << (size - (2 * b - b // 2))
    return successful


def forward():
    for b in (1, 2):
        summed = sum(decision_tree(b, a) for a in range(2**b))
        total = 1 << (8 * b * b)
        assert summed <= (total >> (b - b // 2))
        print("advice", b, "sum across tapes", summed, "/", total)
    for b in range(1, 4097):
        assert (2 * b * b) // (4 * b) == b // 2
        assert 2 * (2 * b - b // 2 - b) >= b


def envelopes():
    # One sample polylog factor. These tests are arithmetic only.
    checked = 0
    for e, k, gap in product(range(8, 20), (1, 2, 5, 16), (1, 2, 4, 8)):
        c = e * k
        log_b = 1 << 20
        log_m = (c + 1) * log_b
        log_r = log_b + 6 * log_m.bit_length()
        # Includes room for a quasilinear counter and the lower simulation.
        assert (e * log_r + 2) * k + gap * log_m.bit_length() < log_m
        assert 2 * log_b + 7 < log_m and log_r < log_m
        checked += 1
    print("padded clock envelopes", checked)


if __name__ == "__main__":
    force()
    paired()
    unrolled()
    forward()
    envelopes()
