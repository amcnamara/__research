"""Finite entropy identities and reversible encodings into a public Ising shell."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, log2


def entropy(weights):
    return -sum(float(w) * log2(w) for w in weights if w)


def entropy_controls():
    cases = 0
    for bath_size, target in [(8, 3), (9, 4), (10, 5)]:
        words = list(product(range(2), repeat=3))
        scores = {x: x[0] + x[1] * x[2] + (x[0] ^ x[1]) * x[2] for x in words}
        old_weights = {x: 2 + sum(x) for x in words}
        total = sum(old_weights.values())
        old = {x: Fraction(w, total) for x, w in old_weights.items()}
        for skew in (False, True):
            joint = []
            conditional_divergence = error = 0.0
            uniform_count = fixed_bond_count = 0
            for x, e in scores.items():
                subsets = list(combinations(range(bath_size), target - e))
                assert len(subsets) == comb(bath_size, target - e)
                weights = [1 + skew * ((0 in b) + (1 in b)) for b in subsets]
                denominator = sum(weights)
                conditional = [Fraction(w, denominator) for w in weights]
                joint.extend(old[x] * w for w in conditional)
                conditional_divergence += float(old[x]) * (log2(len(subsets)) - entropy(conditional))
                error += float(old[x]) * (log2(len(subsets)) - log2(comb(bath_size, target)) + e)
                uniform_count += len(subsets)
                fixed_bond_count += sum(0 in b for b in subsets)
            score = entropy(old.values()) - float(sum(old[x] * e for x, e in scores.items()))
            predicted = log2(comb(bath_size, target)) + score + error - conditional_divergence
            assert abs(entropy(joint) - predicted) < 1e-10
            # Exact effect of pinning one reservoir bond in a uniform shell.
            prob = Fraction(fixed_bond_count, uniform_count)
            assert 0 < prob < 1
            assert abs(log2(uniform_count) - log2(fixed_bond_count) + log2(prob)) < 1e-10
            assert (conditional_divergence > 1e-6) == skew
            cases += 1
    return cases


def unrank_subset(size, count, index):
    assert 0 <= index < comb(size, count)
    subset = []
    for bit in range(size):
        remaining = size - bit - 1
        without = comb(remaining, count) if count <= remaining else 0
        if index >= without:
            subset.append(bit)
            index -= without
            count -= 1
    assert count == index == 0
    return tuple(subset)


def rank_subset(size, subset):
    selected = set(subset)
    count = len(subset)
    index = 0
    for bit in range(size):
        if bit in selected:
            remaining = size - bit - 1
            if count <= remaining:
                index += comb(remaining, count)
            count -= 1
    return index


def encoder_controls():
    cases = seeds_checked = 0
    for table in [(0, 2, 2, 3), (0, 4, 1, 4)]:
        for cells in (4, 5, 6):
            classes = {}
            for word in product(range(4), repeat=cells):
                composition = tuple(Counter(word)[a] for a in range(4))
                classes.setdefault(composition, []).append(word)

            def mass(words):
                return len(words) * Fraction(1, 2 ** sum(table[a] for a in words[0]))

            chosen = max(classes.values(), key=mass)
            cell_energy = sum(table[a] for a in chosen[0])
            restricted_partition = sum(Fraction(1, 2**v) for v in table) ** cells
            assert len(classes) * mass(chosen) >= restricted_partition
            index_by_word = {word: index for index, word in enumerate(chosen)}
            bath_size, target = 13, 6
            minimum = comb(bath_size, target - cell_energy - 1)
            seed_count = 1 << ((len(chosen) * minimum).bit_length() - 1)
            seen = set()
            for seed in range(seed_count):
                word_idx, bath_idx = divmod(seed, minimum)
                word = chosen[word_idx]
                # A nonconstant extra interaction on words of one composition.
                energy = cell_energy + int(word[0] != word[-1])
                bath = unrank_subset(bath_size, target - energy, bath_idx)
                assert energy + len(bath) == target
                assert index_by_word[word] * minimum + rank_subset(bath_size, bath) == seed
                seen.add((word, bath))
            assert len(seen) == seed_count
            seeds_checked += seed_count
            cases += 1
    return cases, seeds_checked


if __name__ == "__main__":
    print("Conditional shell entropy and pinned-bond checks:", entropy_controls())
    print("Composition encoders and distinct reversible seeds:", *encoder_controls())
