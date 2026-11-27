"""Transform the positive amplitudes of the printed shared-check distribution."""

from collections import defaultdict
from itertools import product
from math import prod, sqrt


def channel(kind, selector, reliability):
    if kind == "erasure":
        return ((selector, reliability), (2, 1 - reliability))
    return ((selector, (1 + reliability) / 2), (1 - selector, (1 - reliability) / 2))


def printed_readout(w, kinds, reliabilities, close_variation):
    n = len(kinds)
    dimension = 1 << n
    labels = defaultdict(lambda: [0.0] * (2 * dimension))
    for s, r in product(range(dimension), repeat=2):
        options = []
        for i, (kind, reliability) in enumerate(zip(kinds, reliabilities)):
            pivot = (w >> i) & 1
            first, second = (r >> i) & 1, ((r ^ s) >> i) & 1
            far = channel(kind, (first, second)[pivot], reliability)
            close = channel("binary", (second, first)[pivot], close_variation)
            options.append([(f, c, p*q) for f, p in far for c, q in close if p*q])
        for observed in product(*options):
            key = tuple((f, c) for f, c, _ in observed)
            labels[key][s * 2 + (r.bit_count() % 2)] += prod(p for _, _, p in observed) / dimension**2
    outputs = [0.0] * (2 * dimension)
    for masses in labels.values():
        amplitudes = [sqrt(x) for x in masses]
        step = 1
        while step < len(amplitudes):
            for start in range(0, len(amplitudes), step*2):
                for j in range(start, start+step):
                    a, b = amplitudes[j], amplitudes[j+step]
                    amplitudes[j], amplitudes[j+step] = a+b, a-b
            step *= 2
        for j, value in enumerate(amplitudes):
            outputs[j] += value**2 / len(amplitudes)
    assert abs(sum(outputs) - 1) < 1e-10
    return outputs


def posterior_flag_mass(kinds, reliabilities):
    # Erasures give zero confidence on a blank and unit confidence otherwise.
    # A binary symmetric observation always has confidence d.
    keep = prod(d for kind, d in zip(kinds, reliabilities) if kind == "erasure")
    confidence = prod(d for kind, d in zip(kinds, reliabilities) if kind == "binary")
    return keep * (1 - sqrt(1-confidence**2)) / 2


def main():
    exact = perturbed = 0
    for n in range(1, 4):
        for kinds in product(("binary", "erasure"), repeat=n):
            ds = (0.625, 0.75, 0.875)[:n]
            p = posterior_flag_mass(kinds, ds)
            assert prod(ds)**2/4 <= p + 1e-12 and p <= prod(ds)/2 + 1e-12
            for w in range(1 << n):
                for a in (0, 0.0078125):
                    result = printed_readout(w, kinds, ds, a)
                    flag_index = w*2 + 1
                    if a == 0:
                        for ix, value in enumerate(result):
                            expected = p if ix == flag_index else 1-p if ix == 0 else 0
                            assert abs(value - expected) < 1e-10
                            exact += 1
                    else:
                        assert abs(sqrt(result[flag_index])-sqrt(p)) <= sqrt(n*a) + 1e-10
                        perturbed += 1
    print("Exact flag-and-word probabilities, perturbed bounds:", exact, perturbed)


if __name__ == "__main__":
    main()
