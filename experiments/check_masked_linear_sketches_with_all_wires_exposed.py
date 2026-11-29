"""Check degree reduction, all public masking matrices at a small size, and coherent query laws."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from masked_linear_sketches_with_all_wires_exposed import (
    belongs, bits, inspect_small_subsets, masked_program, row_basis, xor_terms,
)
from relative_quotient_padding import irreducible
from witness_pencils import gf_mul


def parity(word):
    return word.bit_count() & 1


def character(label, word):
    return 1-2*parity(label & word)


def fixed_controls(stats):
    examples = [
        (4, [15], [4,13,3,3,3,4,9,5,5,13,4,6], 4),
        (5, [23,15], [28,11,11,2,7,1,10,30,26,5], 4),
        (6, [55,31], [41,54,13,53,16,46,4,14,11,10,2,24], 3),
    ]
    for n, sketch, matrix, cap in examples:
        listing, outputs = masked_program(n, sketch, matrix)
        total, surviving, bad = inspect_small_subsets(listing, sketch, cap)
        assert bad is None and [listing.labels[j] for j in outputs] == sketch
        stats["compressed wire subsets"] += total
        stats["surviving compressed characters"] += surviving
        full, _ = masked_program(n, sketch, [0]*(cap+1), independent=True)
        total, surviving, bad = inspect_small_subsets(full, sketch, cap if n==4 else 3)
        assert bad is None
        stats["independent-layer wire subsets"] += total
        stats["surviving independent-layer characters"] += surviving
        for failed in ([0]*len(matrix), [(1<<n)-1]*len(matrix)):
            broken, _ = masked_program(n, sketch, failed)
            total, _, bad = inspect_small_subsets(broken, sketch, 2)
            assert bad is not None
            stats["rejected low-rank public matrices"] += 1


def exact_random_matrix_test(stats):
    n, k, sketch = 4, 2, [15]
    template, _ = masked_program(n, sketch, [0]*k)
    cases = []
    for d in (1,2,3):
        for subset in combinations(range(len(template.labels)), d):
            sites = 0
            for j in subset:
                sites |= template.local[j]
            label = xor_terms(template.labels[j] for j in subset) & ((1<<n)-1)
            if not belongs(label, row_basis([*sketch, *(1<<j for j in bits(sites))])):
                cases.append(subset)
    counts = Counter()
    for rows in product(range(1<<n), repeat=k):
        listing, _ = masked_program(n, sketch, rows)
        assert listing.kind == template.kind and listing.local == template.local
        for subset in cases:
            label = xor_terms(listing.labels[j] for j in subset)
            counts[subset] += (label >> n) == 0
    assert len(cases) and set(counts.values()) == {1 << (k*(n-1))}
    stats["dangerous subset / public matrix pairs"] += len(cases)*(1 << (k*n))


def phase_probabilities(first, second):
    """Unnormalized four-point Walsh butterflies, two diagonal phase queries, final Z measurement."""
    after_first = [sum(character(i,j)*phase for j,phase in enumerate(first)) for i in range(4)]
    after_second = [a*b for a,b in zip(after_first, second)]
    answer = [sum(character(y,j)*v for j,v in enumerate(after_second))**2 for y in range(4)]
    assert sum(answer) == 64
    return answer


def coherent_controls(stats):
    n, rows, matrix = 5, [23,15], [28,11,11,2,7,1,10,30,26,5]
    listing, _ = masked_program(n, rows, matrix)
    raw_mask = (1<<n)-1
    rng = Random(56363)
    nonlocal_ids = [j for j,k in enumerate(listing.kind) if k in ("shared computation", "output prefix", "seed")]
    local_ids = [j for j,s in enumerate(listing.local) if s]
    for trial in range(8):
        addresses = rng.sample(nonlocal_ids, 7) + [rng.choice(local_ids)]
        rng.shuffle(addresses)
        labels = [listing.labels[j] for j in addresses]
        allowed = 0
        for j in addresses:
            allowed |= listing.local[j]
        # Independent Fourier expansion of the two-query probability numerator.
        coefficients = [Counter() for _ in range(4)]
        for y,j,i,j2,i2 in product(range(4), repeat=5):
            label = labels[i]^labels[4+j]^labels[i2]^labels[4+j2]
            if not label >> n:
                coefficients[y][label] += character(y,j^j2)*character(j,i)*character(j2,i2)
        by_observed = {}
        for x in range(1<<n):
            predicted = [sum(c*character(label,x) for label,c in part.items()) for part in coefficients]
            accumulated = [0]*4
            for seed in range(1<<len(matrix)):
                word = x | (seed<<n)
                signs = [character(label, word) for label in labels]
                result = phase_probabilities(signs[:4], signs[4:])
                accumulated = [v+r for v,r in zip(accumulated,result)]
            assert accumulated == [v*(1<<len(matrix)) for v in predicted]
            observed = tuple(parity(x&r) for r in rows), x & allowed
            assert by_observed.setdefault(observed, predicted) == predicted
            stats["coherent phase and measurement outcomes"] += 4*(1<<len(matrix))
            for part in coefficients:
                for label, c in part.items():
                    if c:
                        assert belongs(label & raw_mask, row_basis([*rows, *(1<<i for i in bits(allowed))]))
                        stats["surviving two-query coefficients"] += 1
        for _ in range(16):
            inp = [rng.getrandbits(1) for _ in range(listing.inputs)]
            word = sum(v<<j for j,v in enumerate(inp))
            values = listing.evaluate(inp)
            assert values == [parity(word&m) for m in listing.labels]
            for clause in listing.definitions():
                assert any(values[abs(v)-1] == (v>0) for v in clause)
                stats["printed mask-circuit defining rows"] += 1


def local_transcript_test(stats):
    n, rows = 4, [15]
    matrix = [9,2,9,12]
    listing, _ = masked_program(n, rows, matrix)
    # For each two-probe menu compare the complete joint distribution, not just its parity mean.
    for left, right in combinations(range(len(listing.labels)), 2):
        local = listing.local[left] | listing.local[right]
        by_observed = {}
        for x in range(1<<n):
            hist = [0]*4
            for r in range(1<<len(matrix)):
                word = x | (r<<n)
                hist[parity(listing.labels[left]&word)+2*parity(listing.labels[right]&word)] += 1
            key = parity(rows[0]&x), x & local
            assert by_observed.setdefault(key, hist) == hist
            stats["two-probe conditioned outcome tables"] += 1


def seed_lower_bound(stats):
    for dimension, half in ((3, 2), (4, 2), (5, 3), (6, 2)):
        length = (1<<dimension)-1
        mod = irreducible(dimension)
        labels = []
        for v in range(1, length+1):
            v2, power, column = gf_mul(v,v,mod), v, 0
            for j in range(half):
                column |= power << (dimension*j)
                power = gf_mul(power, v2, mod)
            labels.append(column)
        families = [ids for j in range(half+1) for ids in combinations(range(length), j)]
        raw = {xor_terms(labels[i] for i in ids) for ids in families}
        count = sum(comb(length,j) for j in range(half+1))
        assert len(raw) == count
        stats["distinct low-order diagnostic sums"] += count
        # A shorter seed label must collide even when chosen separately for every diagnostic.
        too_small = (count-1).bit_length()-1
        for seed in range(5):
            rng = Random(seed)
            masks = [rng.getrandbits(too_small) for _ in labels]
            seen = {}
            for ids in families:
                label = xor_terms(masks[i] for i in ids)
                if label in seen:
                    bad = set(ids)^set(seen[label])
                    assert 0 < len(bad) <= 2*half
                    assert xor_terms(labels[i] for i in bad) and not xor_terms(masks[i] for i in bad)
                    stats["insufficient seed-space collision witnesses"] += 1
                    break
                seen[label] = ids
            else:
                raise AssertionError("missing pigeonhole collision")


def main():
    stats = Counter()
    for check in (fixed_controls, exact_random_matrix_test, coherent_controls, local_transcript_test,
                  seed_lower_bound):
        check(stats)
    for name, value in stats.items():
        print(value, name)


if __name__ == "__main__":
    main()
