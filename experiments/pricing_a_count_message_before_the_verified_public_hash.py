"""Count advice for the same verified hash search, including failed branches."""
from fractions import Fraction as F
from itertools import product

from reading_a_forced_mask_by_searching_the_public_hash_bucket import (
    HashBody, amplified, parity, parse, public_rows, verify,
)
from searching_a_public_bucket_without_the_witness_count_under_both_clocks import (
    bucket_law, occupancy,
)
from undoing_a_slow_reader_on_the_forced_history_distribution import rows as signed


def dyadic(e):
    return F(1 << e) if e >= 0 else F(1, 1 << (-e))


def widths(d, n, j, price):
    """Unit budgets. Joint probabilities before the final constant thinning.

    Labels at j are formed before any hash is seen. A label contains no
    index among the congruent widths and can also signal abstention.
    """
    q = 1 << d
    assert j <= n-3*d
    if price == "random":
        period = 8*d

        def level(a):
            return dyadic((d-(n-d-a+1)//2)//2)

        # This first coin is the only sender action beyond sending a residue.
        sender = level(j)
        for i in range(j % period, n-3*d+1, period):
            yield i+d, (n-d-i+1)//2, sender*level(i)
    else:
        period = 1 << price
        assert 1 <= price <= d
        for i in range(j % period, n-3*price+1, period):
            e = (n-price-i+1)//2
            yield i+price, e, dyadic(price-e)


def until_stop(n, j, e):
    """Exact upper bound on the spent cap. Every checked global attempt
    stops the run on a verified global mark. Use only the uniform lower
    success 1/8 once an attempt has reached inverse square root density.
    """
    reach = F(1)
    cost = 0
    for t in range(e-3):
        cost += 8*(1 << t)*reach
        if 2*t >= n-max(0, j-1):
            reach *= F(7, 8)**8
    return cost+(1 << e)*reach


def exact_stop(n, count, e):
    """Small instances only. Exact cap expense and probability of continuing."""
    reach = F(1)
    cost = 0
    for t in range(e-3):
        for _ in range(8):
            cost += (1 << t)*reach
            reach *= 1-amplified(count, 1 << n, 1 << t)
    return cost+(1 << e)*reach, reach


def prices():
    checked = 0
    for d in [4, 5, 6, 7, 8, 9]:
        n = (1 << d)-2
        q = 1 << d
        amax = bmax = 0
        for j in range(n-3*d+1):
            for p in ["random", *range(1, d+1)]:
                forced = ordinary = 0
                hit = 0
                for m, e, prob in widths(d, n, j, p):
                    assert 0 < prob <= 1 and 0 < m < q
                    expected = prob*(until_stop(n, j, e) if p == "random" else (1 << e))
                    # Counts in (2^(j-1), 2^j], including j=0.
                    forced += expected*min(1, F(32, 3)*min(dyadic(j-m), 12*dyadic(m-j)))
                    ordinary += expected/q
                    if m == j+(d if p == "random" else p):
                        hit += 1
                        weight = q if p == "random" else 1 << p
                        assert F(weight, 4) <= prob*(1 << e) <= weight
                assert hit == 1
                amax, bmax = max(amax, forced), max(bmax, ordinary)
                assert forced <= 512 and ordinary <= 512
                checked += 1
        print(f"{q=} levels tested through {n-3*d} worst before thinning "
              f"forced<={float(amax):.6g} ordinary<={float(bmax):.6g}")
    print("envelopes", checked)


def guard():
    # Same supporting message. Omitting the initial global tests costs
    # exponentially in the gap on the earlier width, already on raw histories.
    d, j, n = 8, 64, 254
    m, e, coin = next(widths(d, n, j, "random"))
    assert (m, e, coin) == (8, 123, dyadic(-100))
    mass = F(252, 256**2)
    raw = coin * mass * (1 << e)
    safe = coin * mass * until_stop(n, j, e)
    assert raw == 32256 and safe < F(1, 8)
    print(f"wrong width {m=} joint={coin} unguarded={raw} guarded<={float(safe):.8g}")

    trials = 0
    for n in range(4, 12):
        for j in range(n+1):
            for e in range(4, 9):
                paid, reached = exact_stop(n, 1 << j, e)
                assert paid <= until_stop(n, j, e)
                assert reached >= 1-F(1 << (2*e+j), 6*(1 << n))
                trials += 1
    print("exact stopping comparisons", trials)


def packing():
    # All binary codes on seven (arbitrarily interleaved) count levels.
    # Re-indexing by the same physical rank must charge distinct offsets.
    total = 0
    for labels in product(range(2), repeat=7):
        for label in range(2):
            targets = [j for j, value in enumerate(labels) if value == label]
            if not targets:
                continue
            for rank in range(14):
                for cut in range(6):
                    offsets = [rank-j-cut for j in targets if rank >= j+cut]
                    assert len(offsets) == len(set(offsets))
                    assert sum(F(3, 4)**k for k in offsets) <= 4
                    total += 1
    print("packing columns", total)


def signs(n=14):
    # The whole cube is given, so public syntactic forced names help.
    blank = HashBody(n, ())
    suffix = [(-j, a, b) for j in range(4, n+1) for a in (1, -1) for b in (2, -2)]
    for truth in [(1,), (1, 2, 4)]:
        j = (len(truth)-1).bit_length()
        p = HashBody(n, tuple(signed(truth)+suffix))
        [(m, e, coin)] = list(widths(4, n, j, "random"))
        work, live = exact_stop(n, len(truth), e)
        force = paid = score = 0
        for width, y, ratio in bucket_law(16, n):
            for x, hit, f in occupancy(n, y, len(truth)):
                # At most three distinct source words. A random affine row
                # acts independently on any triple. The occupancy calculation
                # conditional on rank is exact by affine transitivity.
                force += ratio*hit*f
                if width == m:
                    paid += ratio*hit*f*coin*work
                    if x:
                        score += ratio*hit*f*coin*live*amplified(x, y, 1 << e)
        assert 0 < score < force and paid <= force*512
        ok = dead = 0
        for bit in [0, 1]:
            tests = tuple((2 << i)+(1-bit)*(i == 0) for i in range(m))
            outcomes = []
            for z in range(2):
                h = p.history(m, 4, tests+(0,)*(p.q-1-m), 7, z)
                arms = public_rows(p, None, h)
                groups, copied, raw, mask = parse(blank, arms)
                assert (copied, raw, mask) == (tests, h, 7)
                assert set(groups) == {(1, 2, a) for a in range(3, n+1)}
                assert all(groups[1, 2, a] == set(range(4)) for a in range(4, n+1))
                words = groups[1, 2, 3]
                assert sorted(words) == list(truth)
                accepted = [x for x in words if not any(parity((2*x+1)&t) for t in copied)]
                if not accepted:
                    dead += 1
                    continue
                [x] = accepted
                b = raw[-1] ^ parity(mask & blank.field.tag(x, blank.t))
                full = blank.complete(raw, b, [x])
                assert verify(p, h, b, arms[b], full) and not verify(p, h, 1-b, arms[1-b], full)
                outcomes.append(b)
                ok += 1
            assert not outcomes or sorted(outcomes) == [0, 1]
        assert ok == dead == 2
        print(f"signed M={len(truth)} {p.n=} active={len(p.base)} {m=} {coin=} "
              f"A={float(paid/force):.7f} score={float(score/force):.9f} "
              f"{ok=} {dead=}")


if __name__ == "__main__":
    packing()
    guard()
    prices()
    signs()
