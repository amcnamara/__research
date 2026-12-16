"""Simultaneous errors with earlier full words, and a public table control."""
from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace

from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, verify,
)


def reply(i, previous, hidden, output, query, mode):
    # Two adaptive probes, one into the hidden bank and one into a
    # public test key. Both use earlier *tails*. All work before the
    # first guess is independent of the unseen labels.
    history = sum((j+1)*k for j, k in enumerate(previous))
    a = query(hidden, (mode + history + i) % 8)
    b = query(i, (a+mode+history//2) % 8)
    return int(b ^ a ^ (output & 1) ^ ((history+mode) >> 1 & 1))


def census():
    # Three predicted labels, key length three, four possibilities per tail.
    # Stop the count on the first wrong prediction. A hidden hit is
    # counted only if the entire output still succeeds.
    N, J, K, q = 8**4, 3, 4, 9
    counts = Counter()
    for mode, invert in product(range(8), range(2)):
        total = hit = 0
        for keys in product(range(8), repeat=4):
            guesses = []

            def query(x, w):
                guesses.append((x, w))
                return keys[x] == w

            for j in range(J):
                answer = reply(j, keys[:j], 3, j, query, mode)
                if (answer ^ invert) != (keys[j] & 1):
                    break
            else:
                total += 1
                hit += ((3, keys[3]) in guesses)
        assert total * 2**J * K**q <= N * (K+1)**q
        assert hit * 2**J * K**q * (2*K) <= N * (K+1)**q * q
        counts[total, hit] += 1
    assert all(0 < a < N and 0 < b < a for a, b in counts)
    # Postponing a guess until *after* feedback makes the theorem false.
    assert (K+1)**J < 2**J * K**J
    print("prediction and joint hit counts out of", N, sorted(counts.items()))


def disjoint():
    # All length-ell-or-shorter codes. For short tests a mode can carry
    # the entire string up to complementation, omitting monochrome words.
    rng = Random(1852781)
    for ell in range(8):
        J = ell+3
        codes = range(1, 2**(ell+1))
        short = {c for c in codes}
        assert short | {(1 << (J-1))-1 ^ c for c in codes} == set(range(1, 2**(J-1)-1))

        def test(block, hidden, blank, traces):
            for c in codes:
                previous, labels = [], set()
                for j, cell in enumerate(block):
                    key = keys[cell]
                    guessed = (sum(previous) + j + c) & 255
                    a = not blank and keys[hidden] == guessed
                    b = keys[cell] == (c+j+sum(previous)+a) & 255
                    # Fixed public pattern modified by actual replies.
                    out = (c >> j & 1) ^ a ^ b
                    labels.add(out ^ (key & 1))
                    previous.append(key)
                if len(labels) == 1:
                    # One orientation simulated by giving back the true
                    # word only after the current prediction is fixed.
                    traces.append((c, labels.pop()))
            return not traces and len({keys[x] & 1 for x in block}) == 2

        B = 16
        selected, rescued, not_first = 0, 0, 0
        for _ in range(24):
            hidden = J*B
            keys = [rng.randrange(256) for _ in range(hidden+1)]
            for index in range(B):
                block = range(J*index, J*(index+1))
                if test(block, hidden, True, []):
                    selected += 1
                    not_first += int(index != 0)
                    traces = []
                    if not test(block, hidden, False, traces):
                        for c, inv in traces:
                            history, hit = [], False
                            for j, cell in enumerate(block):
                                a = keys[hidden] == (sum(history)+j+c) & 255
                                hit |= a
                                b = keys[cell] == (c+j+sum(history)+a) & 255
                                assert (c >> j & 1) ^ a ^ b ^ inv == keys[cell] & 1
                                history.append(keys[cell])
                            assert hit
                        rescued += 1
                    break
        assert selected == 24
        print("length", J, "menus", len(codes), "later block", not_first,
              "blank false passes with hidden hit", rescued)


def public():
    # The same four row addresses, with six key bits each. Printing
    # x=i => key[k]=v uses one proper clause for each (i,k). No source
    # or row map is supplied to solve(). Both arrays are available.
    def solve(layout, arms):
        _, eq, pins, probe = parse(layout, arms)
        clauses = read_source(layout, arms[0])
        x = 0
        for j, row in enumerate(eq):
            assert row >> 1 == 1 << j
            x |= (row & 1) << j
        assert len(eq) == 2 and probe == 8
        key = {}
        for a, b, v in clauses:
            if x == ((a < 0) + 2*(b < 0)):
                assert abs(v) not in key
                key[abs(v)] = int(v > 0)
        assert set(key) == set(range(3, 9))
        value = sum(key[k] << (k-3) for k in key)
        return x + 4*value, (value & 1) ^ pins[-1], pins

    correct = false = 0
    for keys in ((39, 62, 4, 9), (39, 62, 5, 9)):
        clauses = [(1-2*(x & 1), 2-4*(x >> 1), (j+3)*(2*(w >> j & 1)-1))
                   for x, w in enumerate(keys) for j in range(6)]
        p = HashBody(8, clauses)
        layout = SimpleNamespace(**{k: getattr(p, k) for k in
            ('mark', 'n', 'names', 'old', 'prefix', 'D', 'start', 'width_bits')},
            source=())
        for x, sign in product(range(4), range(2)):
            history = p.history(2, 4, [2+(x & 1), 4+(x >> 1)]+[0]*(p.q-3), 8, sign)
            arms = public_rows(p, None, history)
            word, label, pins = solve(layout, arms)
            assert pins == history and word == x + 4*keys[x] and label == (keys[x] & 1)^sign
            for k in range(8):
                wrong = word if k < 2 else word ^ (1 << k)
                b = label if k != 1 else label ^ 1
                result = verify(p, pins, b, arms[b], p.complete(pins, b, [wrong]))
                assert result == (k == 0)
                correct += int(result)
                false += int(not result)
    print("printed", p.n, "names", len(p.base), "base clauses", correct, false)


if __name__ == "__main__":
    census()
    disjoint()
    public()
