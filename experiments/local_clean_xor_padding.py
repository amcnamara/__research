"""Check selector removal and XOR packets while retaining a nonclean exterior."""

from collections import Counter
from fractions import Fraction
from itertools import product

from interior_selector_marginal import W, bridge, mul, private, trace_chain
from sampler_cut_mixtures import mgg_edges, xor_clauses


def check_selector_removal():
    n = 6
    full = (1 << n) - 1
    majority = [d for d in range(full + 1) if d.bit_count() <= n // 2]

    def rotate(d):
        return ((d << 1) & full) | (d >> (n - 1))

    def clear_components(d, roots):
        remove = d & roots
        while True:
            adjacent = rotate(remove) | (remove >> 1) | ((remove & 1) << (n - 1))
            grown = remove | (adjacent & d)
            if grown == remove:
                return d ^ remove
            remove = grown

    q = Fraction(1, 16)
    penalty = q / (1 - 4 * q)
    checks = 0
    for roots in range(1, full + 1):
        images = {d: clear_components(d, roots) for d in majority}
        factor = (1 + penalty) ** roots.bit_count()
        for exterior_field in range(full + 1):
            weight = {d: 16 ** (24 - 3 * (d ^ rotate(d)).bit_count() - (d ^ exterior_field).bit_count())
                      for d in majority}
            preimages = Counter()
            for d, image in images.items():
                assert image & roots == 0 and not (image & ~d)
                assert weight[d] <= q ** (d ^ image).bit_count() * weight[image]
                preimages[image] += weight[d]
            for image, total in preimages.items():
                assert total <= factor * weight[image]
            checks += 1
    return checks


def xor_work_controls(old, vertex, output, auxiliaries):
    controls = []
    for (i, j), aux in zip(product(range(2), repeat=2), auxiliaries):
        first = output != (1 ^ i ^ j)
        for selector, literal in product(range(2), repeat=2):
            forbidden = selector == 1 and literal == first and aux != int(selector and not literal)
            controls.append(int(not forbidden))
        controls.append(int(not aux or old != i or vertex != j))
    return controls


def check_physical_patch():
    z_false, z_true = (sum(map(sum, private(c))) for c in range(2))
    boundaries = comparisons = 0
    for repetitions, length in ((1, 1), (2, 2)):
        rho = Fraction(W ** length + 2, W ** length - 1)
        u = Fraction(z_false, z_true) ** repetitions * rho ** (2 * repetitions)
        body = [mul(private(c), bridge(length)) for c in range(2)]
        probe_tables = [mul(private(c, probe=True), bridge(length, demand=1)) for c in range(2)]
        for old, exterior_a, exterior_b, probe in product(range(2), repeat=4):
            clean, weights = {}, []
            for vertex, output, *aux in product(range(2), repeat=6):
                rows = xor_work_controls(old, vertex, output, aux)
                violations = rows.count(0)
                controls = [exterior_a, *rows[:10], exterior_b, *rows[10:]]
                matrices = [body[c] for c in controls for _ in range(repetitions)]
                weight = trace_chain(matrices + [probe_tables[probe]])
                weights.append((violations, weight))
                if violations == 0:
                    assert output == old ^ vertex and vertex not in clean
                    clean[vertex] = weight
            assert len(clean) == 2 and clean[0] == clean[1]
            for violations, weight in weights:
                assert weight <= clean[0] * u ** violations
                comparisons += 1
            assert sum(weight for _, weight in weights) <= sum(clean.values()) * (1 + u) ** 5
            boundaries += 1
    return boundaries, comparisons


def check_printed_formula():
    edges = [(1 + u, 1 + v) for u, v in mgg_edges(2)] + [(0, 1)]
    packets = list(xor_clauses(5, edges))
    fibers = Counter()
    words = 0
    for bits in product(range(2), repeat=5 + len(edges)):
        failed = sum(not any(bits[abs(lit)-1] == (lit > 0) for lit in clause) for clause in packets)
        wrong = sum(bits[5+i] ^ bits[u] ^ bits[v] for i, (u, v) in enumerate(edges))
        assert failed == wrong
        if failed == 0:
            fibers[bits[:5]] += 1
        words += 1
    assert len(fibers) == 32 and set(fibers.values()) == {1}
    return len(edges), 1 + len(packets), words


def main():
    selectors = check_selector_removal()
    boundaries, comparisons = check_physical_patch()
    edges, clauses, words = check_printed_formula()
    assert Fraction(1, 39 * 2 ** 36) - Fraction(180, 2 ** 94) > Fraction(1, 2 ** 42)
    assert Fraction(1, 39) - Fraction(180, 2 ** 94) > Fraction(1, 40)
    print(f"Verified all selector-removal fibers for {selectors} choices of marked sites and exterior field.")
    print(f"Verified {comparisons} integer ring-weight comparisons over {boundaries} exterior settings.")
    print(f"One old clause plus {edges} XOR packets gives {clauses} clauses, {words} source words checked.")


if __name__ == "__main__":
    main()
