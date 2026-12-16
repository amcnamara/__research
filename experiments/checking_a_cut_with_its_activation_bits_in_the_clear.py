"""Finite falsification tests of the corrected-cut reduction, r1866.

The small proposal below solves a fixed three-bit source by propagation. It
receives only the clauses and coins. No separator for growing SAT is claimed.
Clause names are one-based. The Cut API takes zero-based positions.
"""

from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from hashlib import shake_128
from itertools import product
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut, read_cut
from check_rank_timing_on_two_signed_products import formula
from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from reading_a_surviving_bit_by_splitting_public_multiplication_maps import header
from recovering_a_witness_from_an_unsigned_public_duration import (
    answer,
    gl,
    ok,
    parity_gate,
    product_gate,
    scoped,
    support,
    walsh,
)
from separating_two_public_words_by_one_affine_response import Row


class Gates:
    """Each tag's activation is the AND of r XORs of k+1 affine answers."""

    def __init__(self, n, clauses, m, k, r, rows):
        self.n, self.m, self.k, self.r = n, m, k, r
        assert n >= 3 and m >= 1 and r >= 1 and 2**r >= 2 * k
        self.rows = rows
        assert len(rows) == m * r * (k + 1)
        out = set(clauses)
        self.launch = {}
        self.pins = []
        self.tail_gates = []
        slot = n + m
        for j, a in enumerate(rows):
            assert 0 <= a < 2 ** (n + 1)
            for i in range(n + 1):
                slot += 1
                self.launch[slot - 1] = j
                prev = [] if i == 0 else [slot - 1]
                if i and a >> i & 1:
                    prev.append(i)
                out.update(parity_gate(prev + [slot], (a & 1) if not i else 0, slot))
            self.pins.append(slot)
        self.start = slot

        def gate(x, y, conjunction):
            nonlocal slot
            slot += 1
            if conjunction:
                out.update(product_gate(slot, x, y, slot))
            else:
                out.update(parity_gate([x, y, slot], 0, slot))
            self.tail_gates.append((x - 1, y - 1, conjunction))
            return slot

        self.act = []
        for i in range(m):
            for t in range(r):
                b = self.pins[(i * r + t) * (k + 1)]
                z = b
                for j in range(1, k + 1):
                    z = gate(z, b + j * (n + 1), False)
                a = z if t == 0 else gate(a, z, True)
            self.act.append(a)
            out.update(ternary((-(n + i + 1), a), slot))
        for i, j in product(range(m), repeat=2):
            if i != j:
                out.add(tuple(sorted((-(n + i + 1), -self.act[j], n + j + 1), key=abs)))
        self.size = slot
        self.clauses = tuple(sorted(out))
        assert all(len(c) == len({abs(x) for x in c}) == 3 for c in out)

    def raw(self, w):
        return sum(parity(row & (1 + 2 * w)) << i for i, row in enumerate(self.rows))

    def prefix(self, w):
        z = w
        for i, row in self.launch.items():
            j = (i - self.n - self.m) % (self.n + 1)
            z |= parity(self.rows[row] & (1 + 2 * w) & ((2 << j) - 1)) << i
        return z

    def pair(self, early, y):
        """Given only guessed early bits and raw answers synthesize both ends."""
        z = early
        for i, pin in enumerate(self.pins):
            z &= ~(1 << (pin - 1))
            z |= ((y >> i) & 1) << (pin - 1)
        for i, (a, b, conjunction) in enumerate(self.tail_gates, self.start):
            v, u = z >> a & 1, z >> b & 1
            z |= (v & u if conjunction else v ^ u) << i
        tag = sum((z >> (a - 1) & 1) << i for i, a in enumerate(self.act))
        return z, z | (tag << self.n)

    def addresses(self, cut):
        return tuple(sorted(i for i in cut.nonlinear if i < self.n or i in self.launch))

    def fresh(self, S):
        frozen = {self.launch.get(i) for i in S}
        return tuple(
            next(j for j in range(t, t + self.k + 1) if j not in frozen)
            for t in range(0, len(self.rows), self.k + 1)
        )

    def score(self, cut, early, y):
        a, b = self.pair(early, y)
        return cut(a) ^ cut(b)


@lru_cache(maxsize=128)
def models(L, clauses):
    """Independent verifier for the fixed layout n=m=3. No mask inputs."""
    rows = [[] for _ in range(L + 1)]
    for c in clauses:
        rows[max(6, *map(abs, c))].append(c)
    found = []
    for w in range(64):
        if not ok(rows[6], w):
            continue
        for i in range(7, L + 1):
            valid = [v for v in (w, w | (1 << (i - 1))) if ok(rows[i], v)]
            assert len(valid) <= 1
            if not valid:
                break
            (w,) = valid
        else:
            assert ok(clauses, w)
            found.append(w)
    return tuple(found)


def propose(L, clauses, coin):
    """An explicit finite adversary depending on all clauses and on a coin."""
    words = models(L, clauses)
    if len(words) != 2:
        return Cut(0, (), 0)
    a, b = words
    rnd = int.from_bytes(shake_128(repr((clauses, coin)).encode()).digest(32), "big")
    different = tuple(support(a ^ b))
    i = different[rnd % len(different)]
    # Two full extensions may come from two different payloads when
    # neither activates any tag. The promise is on full extensions.
    if (a ^ b) & 7:
        return Cut(1 << i, (), 0)
    # Select an original bit, an affine prefix, or the matching activation.
    # The visible activations are every fifth later gate at these parameters.
    exposed = (rnd % 3, 6 + (rnd % 72), 82 + 5 * (i - 3))
    j = exposed[coin % 3]
    assert 3 <= i < 6 and j < L and a >> j & 1 == b >> j & 1
    cut = Cut(rnd >> 8 & ((1 << L) - 1), (i, j), 8)
    if cut(a) == cut(b):
        cut = Cut(cut.linear ^ (1 << i), cut.nonlinear, cut.table)
    return cut


def normalized(L, k, out):
    """Check the type of a completed reply, treating None as a timeout."""
    if (
        isinstance(out, Cut)
        and type(out.linear) is int
        and 0 <= out.linear < 1 << L
        and type(out.nonlinear) is tuple
        and len(out.nonlinear) <= k
        and all(type(i) is int and 0 <= i < L for i in out.nonlinear)
        and type(out.table) is int
        and 0 <= out.table < 1 << (1 << len(out.nonlinear))
    ):
        return out
    return Cut(0, (), 0)


def pilot(cs, rows):
    return Gates(3, cs, 3, 2, 2, rows)


def scatter(bits, ids):
    return sum((bits >> j & 1) << i for j, i in enumerate(ids))


def comparison():
    # Sweep all aggregate letters via six designated rows, keeping all
    # upstream positions. The adaptive prefix need not avoid those rows.
    rng = Random(120616)
    cases = agreement = odd = fair = surrogate = tosses = 0
    seen = set()
    maxima = Counter()
    byS = Counter()
    for w in range(8):
        clauses = formula([w])
        base = [rng.getrandbits(4) for _ in range(18)]
        for i in range(64):
            rows = [
                a ^ int(j % 3 == 0 and bool(i >> (j // 3) & 1))
                for j, a in enumerate(base)
            ]
            f = pilot(clauses, rows)
            assert f.size == 93
            y = f.raw(w)
            z = f.prefix(w)
            a, b = f.pair(z, y)
            words = models(f.size, f.clauses)
            assert set(words) == {a, b}
            cases += 1
            odd += parity((a ^ b) >> 3)
            if a != b:
                agreement += 1
                # Uniform parity on all the physical positions reduces
                # exactly to parity of a uniform three-bit coefficient.
                assert sum(parity(t & ((a ^ b) >> 3)) for t in range(8)) == 4
                fair += 4
            for coin in range(3):
                cut = normalized(f.size, 2, propose(f.size, f.clauses, coin))
                S = f.addresses(cut)
                seen.add(S)
                real = cut(a) ^ cut(b)
                assert real == int(a != b)
                guess = z & sum(1 << s for s in S)
                assert real == f.score(cut, guess, y)
                if cases % 19 == 0:
                    restored = read_cut(cut, f.size, 2)
                    assert all(
                        restored(q) == cut(q) for q in (a, b, 0, 1, (1 << f.size) - 1)
                    )
                fresh = f.fresh(S)
                # Averaging over each fresh XOR gives the exact surrogate
                # marginal because no selected early probe touches it.
                scores = [f.score(cut, guess, y ^ scatter(u, fresh)) for u in range(64)]
                assert sum(scores) <= 32
                maxima[sum(scores)] += 1
                surrogate += sum(scores)
                byS[tuple(sorted(cut.nonlinear))] += 64 * real - sum(scores)
                tosses += 1
                # At the real origin, unnormalized nonconstant Walsh mass
                # equals 64 times the actual score minus the sum.
                assert sum(walsh(scores)[1:]) == 64 * real - sum(scores)
    assert agreement == 37 * 8 and tosses == 3 * 8 * 64
    # A single ordinary parity appears to beat half if and only if one
    # drops the collisions here. It has zero advantage over resampling.
    assert odd == 28 * 8
    assert sum(byS.values()) == 64 * 3 * agreement - surrogate
    print(
        "all-tag parity",
        Fraction(odd, cases),
        "on pairs only",
        Fraction(odd, agreement),
    )
    print(
        "visible proper names",
        f.size,
        "layouts",
        cases,
        "pairs",
        agreement,
        "fair",
        Fraction(fair, 8 * agreement),
        "early sets",
        len(seen),
        "all sets",
        len(byS),
    )
    print(
        "adaptive",
        tosses,
        "real",
        Fraction(agreement, cases),
        "synthetic",
        Fraction(surrogate, tosses * 64),
        "counts over 64",
        sorted(maxima.items()),
        "best address",
        byS.most_common(1),
    )


def adverse():
    # The clock has already returned a timeout sentinel here. No claim
    # about administrative enforcement of a machine clock in Python.
    for bad in [
        None,
        "nonsense",
        Cut(-1, (), 0),
        Cut(0, (93,), 1),
        Cut(0, (-1,), 0),
        Cut(0, (1, 2, 3), 0),
        Cut(0, (1, 2), 16),
    ]:
        assert normalized(93, 2, bad) == Cut(0, (), 0)
    # A semantic promise JUST on the two endpoints is vacuous. The OR of
    # all tags always separates, although its degree-two truncation misses.
    f = pilot(formula([5]), [1, 0, 0] * 6)
    a, b = models(f.size, f.clauses)

    def anytag(w):
        return int(bool((w >> 3) & 7))

    assert anytag(a) != anytag(b)
    recovered = read_cut(anytag, f.size, 2)
    assert recovered(a) == recovered(b)
    assert any(Cut(1 << i, (), 0)(a) != Cut(1 << i, (), 0)(b) for i in range(3, 6))
    # There must not be an extra gate naming the OR of all tags.
    assert ((a ^ b) >> 3) == 7
    # Conversely both extensions can be dormant when the initial
    # source has two payloads. The separator must still work on the pair.
    dormant = pilot(formula([0, 5]), [0] * 18)
    x, y = models(dormant.size, dormant.clauses)
    assert (x & 7, y & 7) == (0, 5) and not (x | y) & 56
    for coin in range(3):
        c = propose(dormant.size, dormant.clauses, coin)
        assert c(x) != c(y)
    # With k=2 and only one raw bit per XOR, freezing two observed
    # raw answers for tag 0 could certify activation. In the hardened
    # version, every address pair leaves all six XORs free.
    for i, j in product(range(f.size), repeat=2):
        use = f.fresh((i, j))
        assert len(use) == len(set(use)) == 6 and not set(use) & {
            f.launch.get(i),
            f.launch.get(j),
        }
    print(
        "rejected 7 malformed replies or timeouts, exposed endpoint-only OR",
        "and checked",
        f.size**2,
        "ordered address pairs",
    )


def measure(cs, rng):
    # Finite end-to-end controlled row. Only the first mask varies;
    # the other XOR answers are fixed by constant rows. No guesses
    # of the payload, membership in a bucket or forced status are inputs.
    spectra = {}
    for row in range(16):
        f = pilot(cs, [row, 0, 0, 1] + [0] * 14)
        for coin in range(3):
            cut = normalized(f.size, 2, propose(f.size, f.clauses, coin))
            S = f.addresses(cut)
            if any(f.launch.get(i) == 0 for i in S):
                continue
            # Missing entries mean zero contribution, even on hostile
            # off-promise rows. Never divide by the address-selection rate.
            for b in range(1 << len(S)):
                guess = scatter(b, S)
                pulse = spectra.setdefault((S, b), [0] * 16)
                pulse[row] += f.score(cut, guess, 9) - f.score(cut, guess, 8)
    # Find candidates by the standard shifted predictor list. Its inputs
    # are exact averages over the three choices on this small cube only.
    for pulse in spectra.values():
        if not any(pulse):
            continue
        # A common factor of six does not change any Walsh vote.
        modes = gl(Row(4), pulse.__getitem__, Fraction(1, 12), rng)
        for mode in sorted(modes):
            if mode & 1 and ok(cs, mode >> 1):
                return mode >> 1
    return None


def signed():
    rng = Random(33187)
    # An empty, a multivalued and every singleton source on three bits.
    for w in range(8):
        assert measure(formula([w]), rng) == w
    assert measure(formula([]), rng) is None

    @cache
    def frozen_solve(n, cs):
        assert n == 3
        return measure(cs, rng)

    def solve(n, cs):
        # Reuse one checked run per payload to test the sign restoration.
        return frozen_solve(n, tuple(cs))

    def isolate(n, cs):
        # With at most two source words all sixteen width-one affine rows
        # already suffice. There is no test for successful isolation here.
        for row in rng.sample(range(16), 16):
            t, more = scoped(n, cs, [row])
            candidate = solve(t, more)
            if candidate is not None and ok(more, candidate) and ok(cs, candidate):
                return candidate
        return None

    results = Counter()
    isolated = Counter()
    for good in ([0, 5], [], [3]):
        body = HashBody(3, formula(good))
        for u, v, row, mask, z in product(
            (0, 1), (0, 4), (0, 1, 2, 3), (0, 2, 1 << 7), range(2)
        ):
            hist = body.history(u, v, [row] + [0] * (body.q - 2), mask, z)
            arms = public_rows(body, None, hist)
            # No history, signs or survivors passed to the search callback.
            bit, found = answer(3, arms, solve, rng)
            alive = [x for x in good if not u or v < 4 or not parity(row & (1 + 2 * x))]
            allowed = {z ^ parity(mask & body.field.tag(x, body.t)) for x in alive}
            status = (
                "dead" if not alive else "flexible" if len(allowed) > 1 else "forced"
            )
            results[status, found is not None] += 1
            if len(alive) == 1:
                assert found == alive[0] and bit in allowed
            if found is not None:
                assert found in alive and bit in allowed
            else:
                assert bit in (0, 1)
            choice, candidate = answer(3, arms, isolate, rng)
            isolated[status, candidate is not None] += 1
            if alive:
                assert candidate in alive and choice in allowed
            else:
                assert candidate is None
            if status == "forced":
                assert allowed == {choice}
            # A malformed putative model cannot bypass the outer checker.
            assert answer(3, arms, lambda n, cs: 1 << n, rng)[1] is None
        # The full header has to use both offset lists. A repeated marker
        # must fail, regardless of the solver.
        try:
            header(3, (arms[0], arms[0]))
        except ValueError:
            pass
        else:
            raise AssertionError("duplicated marker survived")
    print("signed trials", body.n, sorted(results.items()), "bad markers rejected", 3)
    print("all single-row isolations", sorted(isolated.items()))


if __name__ == "__main__":
    comparison()
    adverse()
    signed()
