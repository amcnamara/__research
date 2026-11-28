"""Check the transfer and conditional pin odds behind exchange of the two diamond wings."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod

from interior_selector_marginal import bridge, mul, power, private, trace_chain
from permuted_cycle_body_edges import even_block, form, symmetrizer
from sampler_local_views import mgg_edges


def moment_checks(k):
    raw = [mul(private(c), bridge(k)) for c in (0, 1)]
    powers = [[even_block(power(m, d)) for d in (1, 2, 3)] for m in raw]
    metric = symmetrizer([ms[0] for ms in powers])
    cases = 0
    for x, y in product(range(-3, 5), repeat=2):
        if x == y == 0:
            continue
        vec = (x, y)
        left = tuple(sum(metric[i][j] * vec[j] for j in range(2)) for i in range(2))
        norm = sum(l * r for l, r in zip(left, vec))
        f, t = [[Fraction(form(m, left, vec), norm) for m in ms] for ms in powers]
        if not f[0]:
            continue
        assert f[1] ** 2 == f[0] * f[2] and t[1] ** 2 <= t[0] * t[2]
        assert any(f[d - 1] * t[0] ** d != t[d - 1] * f[0] ** d for d in (2, 3))
        cases += 1
    with localcontext() as ctx:
        ctx.prec = 100
        def ratios(blend):
            mixed = [[(1 - blend) * powers[1][0][i][j] + blend * powers[0][0][i][j]
                      for j in range(2)] for i in range(2)]
            (a, b), (c, d) = mixed
            eigen = (a + d + ((a - d) ** 2 + 4 * b * c).sqrt()) / 2
            l, r = (c, eigen - a), (b, eigen - a)
            f, t = [[form(m, l, r) for m in ms] for ms in powers]
            return [f[d - 1] / t[d - 1] / (f[0] / t[0]) ** d for d in (2, 3)]

        low, high = Decimal(0), Decimal(1)
        assert ratios(low)[0] > 1 > ratios(high)[0]
        for _ in range(210):
            mid = (low + high) / 2
            if ratios(mid)[0] > 1:
                low = mid
            else:
                high = mid
        pair, triple = ratios((low + high) / 2)
        assert abs(pair - 1) < Decimal("1e-55") and abs(triple - 1) > Decimal("1e-55")
        return cases, float(triple - 1)


def clamped_literal_layout(k, bundle):
    # All Boolean selectors, gates and rewards are zero. With zero shared
    # endpoints, only the one-valued wing's pin clause fails.
    m = 3 * (4 + 50 + 16 + 2 * len(mgg_edges(4)))
    letters = [mul(private(c), bridge(k)) for c in (0, 1)]
    probe = mul(private(0, probe=True), bridge(k, demand=1))
    marked = (0, 1, 4) if bundle == 2 else (0, 1, 2)
    unmarked = (m // 4, m // 2, 3 * m // 4)
    def weight(failures):
        pieces = []
        used = 0
        for i in failures:
            pieces.extend((power(letters[1], i - used), letters[0]))
            used = i + 1
        return trace_chain(pieces + [power(letters[1], m - used), probe])
    odds = Fraction(weight(marked), weight(unmarked))
    assert odds != 1
    return float(odds - 1)


def mixed_unit_traces(k):
    raw = [mul(private(c), bridge(k)) for c in (0, 1)]
    units = [power(m, d) for m in raw for d in (1, 2, 3)]
    matrices = [even_block(m) for m in units]
    checked = 0
    for labels in ((0, 1, 3), (2, 2, 3, 5), (0, 1, 2, 3, 4, 5), (1, 1, 4, 4, 5)):
        orders = set(permutations(labels))
        mean = Fraction(sum(trace_chain([units[i] for i in order]) for order in orders), len(orders))
        counts = [labels.count(i) for i in range(6)]
        m = len(labels)
        with localcontext() as ctx:
            ctx.prec = 90
            l, r = (Decimal(1), Decimal(1)), (Decimal(1), Decimal(1))
            for _ in range(25):
                norm = sum(a * b for a, b in zip(l, r))
                activities = [form(mat, l, r) / norm for mat in matrices]
                h = [[sum(counts[q] * matrices[q][i][j] / activities[q] for q in range(6))
                      for j in range(2)] for i in range(2)]
                (a, b), (c, d) = h
                eigen = (a + d + ((a - d) ** 2 + 4 * b * c).sqrt()) / 2
                l, r = (c, eigen - a), (b, eigen - a)
            assert abs(eigen - m) < Decimal("1e-75")
            model = prod(activities[i] for i in labels)
            probability = (Decimal(factorial(m)) / prod(factorial(j) for j in counts)
                           * prod((Decimal(j) / m) ** j for j in counts if j))
            observed = Decimal(mean.numerator) / mean.denominator
            assert observed <= 3 * model / probability
        checked += len(orders)
    return checked


def scalar_swaps():
    # Integrate the gate and reward bits. Four selectors vary, and twelve
    # exterior selectors and the two shared endpoints specify each boundary.
    grid = mgg_edges(4)
    edges = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3))
    free = (2, 3, 6, 11)
    cases = 0
    for lam in (Fraction(1, 3), Fraction(2, 5)):
        wall = 2 * lam / (1 + lam ** 2)
        for context in (0, 1, 0x5a5a, 0xffff):
            for a, b in product(range(2), repeat=2):
                base = inactive = 0
                marked = {Fraction(4, 3): 0, Fraction(3, 4): 0}
                for choices in product(range(2), repeat=len(free)):
                    tau = [(context >> i) & 1 for i in range(16)]
                    for i, value in zip(free, choices):
                        tau[i] = value
                    exterior = lam ** sum(tau[i] != tau[j] for i, j in grid)
                    exterior *= prod(1 + lam ** (1 - bit) for bit in tau)
                    for swap in (0, 1):
                        for left in (0, 1):
                            wings = (left, 1 - left)
                            word = (a, b, wings[swap], wings[1 - swap])
                            weight = exterior * lam ** sum(x * (1 - tau[i]) for i, x in enumerate(word))
                            for i, (v, w) in enumerate(edges):
                                if word[v] != word[w]:
                                    weight *= wall ** tau[4 + 2 * i + word[v]]
                            if left:
                                for ratio in marked:
                                    marked[ratio] += weight * ratio ** (1 - tau[2 + swap])
                            else:
                                base += weight
                                inactive += weight * (1 - tau[3 - swap])
                assert 0 < inactive < base
                for ratio, weight in marked.items():
                    assert weight == base + (ratio - 1) * inactive
                    cases += 1
    return cases


if __name__ == "__main__":
    controls = [moment_checks(k) for k in (1, 2, 4)]
    print(f"Verified {sum(n for n, _ in controls)} exact rank-one and unequal activity comparisons.")
    print("Triple activity changes at the pair-neutral tilt  " + ", ".join(f"{v:.7g}" for _, v in controls))
    literal = [clamped_literal_layout(k, d) for k, d in product((1, 2, 4), (2, 3))]
    print("Six literal clamped ring odds minus one  " + ", ".join(f"{v:.7g}" for v in literal))
    print(f"Summed {sum(mixed_unit_traces(k) for k in (1, 2, 4)):,} unit orders for the multiletter trace bound.")
    print(f"Verified {scalar_swaps()} boundary-conditioned unequal-wing odds after summing local selectors.")
