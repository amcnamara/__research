"""Finite checks of fresh versus reused terminal data and the exact classical reader."""

from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product

from terminal_bit_walks_on_fresh_oracle_rows import (
    binary_reader, dot_phase, exit_weights, forbidden_completion, greedy_exit, walsh_weights,
)


def weight_audit():
    checked = witnesses = 0
    for size in range(1, 7):
        for denominator in range(1, 17):
            for bars in combinations(range(denominator + size - 1), size - 1):
                dividers = (-1, *bars, denominator + size - 1)
                weights = tuple(b - a - 1 for a, b in zip(dividers, dividers[1:]))
                sums = {0}
                for w in weights:
                    sums |= {p + w for p in sums}
                failure = any(denominator < 3*p < 2*denominator for p in sums)
                example = forbidden_completion(weights)
                assert failure == (example is not None)
                assert (not failure) == (3*max(weights) >= 2*denominator or
                    sum(w > 0 for w in weights) == 3 and all(3*w == denominator for w in weights if w))
                if example is not None:
                    assert denominator < 3 * sum(weights[i] for i in example) < 2*denominator
                checked += 1
                witnesses += failure
    return checked, witnesses


def xor_tree_audit():
    depth = 2
    route_sites = 2 * ((1 << depth) - 1)
    address_count = route_sites + (1 << depth)
    outputs = []
    live = set()
    for value in range(1 << address_count):
        def route(v, z):
            return (value >> (2*(v-1) + z)) & 1

        def terminal(a):
            return (value >> (route_sites+a)) & 1

        def bank(prefix):
            v = 1
            for bit in prefix:
                v = 2*v+bit
            return route(v, 0) | (route(v, 1) << 1)

        law = exit_weights(depth, 1, bank)
        assert len(law) == 1
        leaf, mass = next(iter(law.items()))
        decision = binary_reader(depth, route, terminal)
        assert decision == terminal(2*leaf[0] + leaf[1]) and mass == 16
        outputs.append(decision)
    for i in range(address_count):
        if any(y != outputs[x ^ (1 << i)] for x, y in enumerate(outputs)):
            live.add(i)
    assert len(live) == 10
    one_words = sum(y << i for i, y in enumerate(outputs))
    masks = [sum(1 << x for x in range(len(outputs)) if x & (1 << i))
             for i in range(address_count)]

    @cache
    def solve(possible):
        if not (possible & one_words) or not (possible & ~one_words):
            return 0
        return 1 + min(max(solve(possible & m), solve(possible & ~m))
                       for m in masks if possible & m and possible & ~m)

    assert solve((1 << len(outputs))-1) == 5
    for n in range(1, 6):
        for assumption in range(1 << (2*n+1)):
            def route(v, bit):
                return (assumption >> (2*(v.bit_length()-1)+bit)) & 1

            def terminal(leaf):
                return ((assumption >> (2*n)) & 1) ^ (leaf.bit_count() & 1)
            assert binary_reader(n, route, terminal) == (assumption.bit_count() & 1)
    traces = []
    for n in (16, 64, 128):
        reads = []
        def access(address):
            reads.append(address)
            return sha256(str(address).encode("ascii")).digest()[0] & 1
        answer = binary_reader(n, lambda v, z: access(("route", v, z)),
                                lambda v: access(("exit", v)))
        assert len(set(reads)) == len(reads) == 2*n+1
        traces.append((n, len(reads), answer))
    return len(outputs), len(live), solve.cache_info().currsize, traces


def nonlinear_rows():
    counts = []
    for width in range(1, 5):
        size = 1 << width
        affine = [dot_phase(i, width, bit) for i in range(size) for bit in (0, 1)]
        histogram = Counter()
        for row in range(1 << size):
            weights = walsh_weights(width, row)
            distance = min((row ^ word).bit_count() for word in affine)
            assert max(weights) == (size-2*distance)**2
            witness = forbidden_completion(weights)
            assert (witness is None) == (3*(size-2*distance)**2 >= 2*size*size)
            histogram[distance, witness is None] += 1
        counts.append((width, sum(histogram.values()), sum(c for (d, ok), c in histogram.items() if ok)))
    for width in range(2, 8):
        bent = sum(int((z & 3)==3) << z for z in range(1 << width))
        law = exit_weights(4, width, lambda v: 0 if v else bent)
        assert len(law) == 4 and len(set(law.values())) == 1
        assert Fraction(sum(p for v,p in law.items() if v[0] & 1), sum(law.values())) == Fraction(1,2)
    law = exit_weights(2, 4, lambda v: 1 if v in ((), (0,)) else 0)
    path, probability = greedy_exit(2, 4, lambda v: 1 if v in ((), (0,)) else 0)
    assert path == (0,0) and probability == Fraction(2401,4096)
    assert Fraction(law[path], sum(law.values())) == probability
    return counts, probability


def lying_transcripts():
    # Two opposing affine labels. Balance the received disagreements even when addresses adapt.
    cases = 0
    for width in range(4, 10):
        size = 1 << width
        errors = max(d for d in range(size//2+1) if 3*(size-2*d)**2 >= 2*size*size)
        for seed in range(40):
            asked = {}
            disagreements = 0
            address = seed % size
            for index in range(2*errors):
                while address in asked:
                    address = (address + 1) % size
                if address & 1:
                    bit = disagreements % 2
                    disagreements += 1
                else:
                    bit = 0
                asked[address] = bit
                address = (address * 13 + seed + 11*index + (23 if bit else 7)) % size
            for label in (0, 1):
                base = dot_phase(label, width)
                candidate = base
                for z, bit in asked.items():
                    if (base >> z) & 1 != bit:
                        candidate ^= 1 << z
                assert (candidate ^ base).bit_count() <= errors
                weights = walsh_weights(width, candidate)
                yes_mass = sum(weights[1::2])
                assert 3*(yes_mass if label else sum(weights)-yes_mass) >= 2*size*size
                assert all((candidate>>z)&1 == bit for z,bit in asked.items())
                cases += 1
    return cases


def reused_terminal_control():
    # Three sampled Boolean multiplexers, k=1. Exact dyadic amplification uses three runs.
    def answers(word):
        return [((word >> (3*j+1 + ((word >> (3*j)) & 1))) & 1) for j in range(3)]
    results = []
    for word in range(512):
        values = answers(word)
        p = Fraction(sum(w*v for w,v in zip((3,3,2), values)), 8)
        counted = 0
        for choices in product(range(3), repeat=3):
            observed = [values[i] for i in choices]
            majority = int(sum(observed) >= 2)
            representative = choices[observed.index(majority)]
            assert values[representative] == majority
            if majority:
                a,b,c = choices
                weights = (3,3,2)
                counted += weights[a]*weights[b]*weights[c]
        assert Fraction(counted,512) == p*p*(3-2*p)
        truth = int(sum(values) >= 2)
        assert (counted >= 350 if truth else counted <= 162)
        results.append(truth)
    relevant = sum(any(a != results[x ^ (1 << i)] for x,a in enumerate(results)) for i in range(9))
    sensitive = max(sum(a != results[x ^ (1 << i)] for i in range(9)) for x,a in enumerate(results))
    assert (relevant, sensitive) == (9,4)
    k = 8
    stride = k + (1 << k)
    def large_value(word):
        total = 0
        for i in range(3):
            start = i * stride
            selector = (word >> start) & ((1 << k)-1)
            total += (word >> (start+k+selector)) & 1
        return total >= 2
    center = (1 << k) | (1 << (stride+k))
    attained = sum(large_value(center) != large_value(center ^ (1 << bit))
                   for bit in range(3*stride))
    for j in range(3):
        other = (j+1) % 3
        for pos in range(stride):
            if pos < k:
                local = 1 << k
            else:
                local = (pos - k) | (1 << pos)
            witness = (local << (j*stride)) | (1 << (other*stride+k))
            assert large_value(witness) != large_value(witness ^ (1 << (j*stride+pos)))
    assert attained == 18 and 3*stride == 792
    return relevant, sensitive, 3*stride, attained


if __name__ == "__main__":
    print("exit laws and explicit middle completions", weight_audit())
    print("classical decision depth, global relevance and growing read traces", xor_tree_audit())
    print("Walsh routing laws, all-table rows and two-mark failure", nonlinear_rows())
    print("indistinguishable adaptive near-affine completions", lying_transcripts())
    print("reread-terminal multiplexers, relevant vs pointwise sensitivities", reused_terminal_control())
