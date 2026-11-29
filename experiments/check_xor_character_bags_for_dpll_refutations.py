"""Replay the quartic refutation, linear-bag gluing, and ordinary clause controls."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_fourier_moments_on_canonical_xor_trees import character, fails
from check_steiner_moments_for_reused_xor_gates import binary_projective_source, exact_sat, rhs
from fourier_moments_on_canonical_xor_trees import CharacterCircuit, CharacterProof
from xor_character_bags_for_dpll_refutations import (
    compile_refutation, failed_event, find_refutation, subsets, verify_zero_steps,
)


def projective_refutation():
    rows = binary_projective_source(6, 202)
    tree = find_refutation(rows)
    previous_answer, search = exact_sat(rows)
    steps, branch_bags = compile_refutation(rows, tree)
    zero_count, assignments = verify_zero_steps(rows, steps)
    assert previous_answer is None and tree.leaves == search["closed leaves"] == 29
    assert len(steps) == search["unit writes"]+tree.leaves
    bags = branch_bags | {step.bag for step in steps}
    masks = {m for bag in bags for m in subsets(bag)}
    circuit = CharacterCircuit(63, masks)
    proof = CharacterProof(circuit)
    pairs = 0
    for bag in sorted(bags):
        indices = sorted(subsets(bag))
        for i, u in enumerate(indices):
            for v in indices[i:]:
                assert proof.product(u, v) <= 3*max(0, bag.bit_count()-1)
                pairs += 1
    upper = tree.leaves.bit_length()-1+3
    assert all(bag.bit_count() <= upper for bag in bags)
    depths = [0]*64
    for a, b in circuit.gates:
        depths.append(1+max(depths[a], depths[b]))
    yes = []
    for row in rows:
        scope = tuple(map(abs, row))
        signs = next(s for s in product((-1, 1), repeat=3) if min(s) != max(s) and rhs(s) == rhs(row))
        yes.append(tuple(s*v for s, v in zip(signs, scope)))
    atoms = 0
    for word in (0, (1 << 63)-1):
        assert not any(fails(r, word) for r in yes)
        values = [1]+[character(1 << j, word) for j in range(63)]
        for a, b in circuit.gates:
            values.append(values[a]*values[b])
        assert all(values[w] == character(mask, word) for mask, w in circuit.wires.items())
        atoms += len(values)
    return dict(rows=len(rows), branches=tree.leaves-1, unit_steps=search["unit writes"],
                leaves=tree.leaves, zero_marginals=zero_count, local_cover_checks=assignments,
                bags=len(bags), width=max(b.bit_count() for b in bags), masks=len(masks),
                gates=len(circuit.gates), depth=max(depths), upper_triangle_pairs=pairs,
                degree_four_transfers=proof.gram.counts["degree-four transfers"],
                paired_yes_wire_values=atoms)


def span(basis):
    out = {0}
    for b in basis:
        out |= {a ^ b for a in out}
    return out


def restriction(word, basis):
    return sum(((word & b).bit_count() & 1) << j for j, b in enumerate(basis))


def linear_bag_laws():
    # The separators are parity directions which need not be members of either displayed basis.
    q = 8
    basis = ((1, 2, 4), (6, 8, 16), (24, 32, 64), (3, 128))
    parents = (None, 0, 1, 0)
    stats = Counter()
    rng = Random(2026)
    for _ in range(12):
        trans = [1 << i for i in range(q)]
        for _ in range(50):
            a, b = rng.sample(range(q), 2)
            trans[a] ^= trans[b]
        assert len(span(trans)) == 1 << q
        def renamed(v):
            w = 0
            for j, e in enumerate(trans):
                if v & (1 << j):
                    w ^= e
            return w
        bags = [tuple(map(renamed, b)) for b in basis]
        spaces = list(map(span, bags))
        previous = {0}
        separators = []
        for i, space in enumerate(spaces):
            cut = space & previous
            assert cut == ({0} if i == 0 else space & spaces[parents[i]])
            separators.append(tuple(cut-{0}))
            previous = {a ^ b for a in previous for b in space}
        assert len(previous) == 1 << q
        weights = [rng.randrange(0, 8) if restriction(x, bags[1]) != 0 else 0 for x in range(1 << q)]
        norm = sum(weights)
        laws, overlaps = [], []
        for bag, separator in zip(bags, separators):
            law, overlap = Counter(), Counter()
            for x, weight in enumerate(weights):
                law[restriction(x, bag)] += Fraction(weight, norm)
                overlap[restriction(x, separator)] += Fraction(weight, norm)
            moments = {a: sum(w*character(a, x) for x, w in enumerate(weights)) for a in span(bag)}
            for x in range(1 << q):
                density = sum(m*character(a, x) for a, m in moments.items())
                assert density == norm*len(moments)*law[restriction(x, bag)]
                stats["bag inverse entries"] += 1
            laws.append(law)
            overlaps.append(overlap)
        glued = {}
        for x in range(1 << q):
            weight = laws[0][restriction(x, bags[0])]
            for i in range(1, len(bags)):
                if not weight:
                    break
                cut_prob = overlaps[i][restriction(x, separators[i])]
                assert cut_prob
                weight *= laws[i][restriction(x, bags[i])]/cut_prob
            glued[x] = weight
        assert sum(glued.values()) == 1 and min(glued.values()) >= 0
        for bag, law in zip(bags, laws):
            marginal = Counter()
            for x, probability in glued.items():
                marginal[restriction(x, bag)] += probability
            assert marginal == law
            stats["recovered bag atoms"] += len(law)
        stats["complete glued words"] += len(glued)
    # Pairwise overlap tables alone would accept these inconsistent prescribed bits.
    assert all(span((a,)) & span((b,)) == {0} for a, b in ((1, 2), (2, 3), (3, 1)))
    assert all(restriction(x, (1, 2, 3)) != 4 for x in range(4))
    return stats


def clause_chain(length, final):
    # Source sites 1,...,length+1 are the successive implication variables.
    start_pads, end_pads = ((2*length+i, 2*length+i+1) for i in (2, 4))
    def pin(site, pads):
        p, q = pads
        return [(site, i*p, j*q) for i, j in product((-1, 1), repeat=2)]
    groups = [pin(1, start_pads)]
    for i in range(1, length+1):
        dummy = length+1+i
        groups.append([(-i, i+1, dummy), (-i, i+1, -dummy)])
    groups.append(pin((length+1) if final else -(length+1), end_pads))
    return groups


def ordinary_width():
    stats = Counter()
    for length in (1, 2, 3, 4, 9, 32, 128):
        for final in (False, True):
            groups = clause_chain(length, final)
            last_scope, counts = 0, {0: 1}
            for index, group in enumerate(groups):
                scope = failed_event(group[0])[0]
                assert all(failed_event(r)[0] == scope for r in group)
                overlap = scope & last_scope
                previous = Counter()
                for x, count in counts.items():
                    previous[x & overlap] += count
                counts = {word: previous[word & overlap] for word in subsets(scope)
                          if not any(fails(row, word) for row in group)}
                assert scope.bit_count() == 3 and overlap.bit_count() == (index > 0)
                last_scope = scope
                stats["literal bag assignments"] += 8
            result = sum(counts.values())
            assert result == ((1 << (length+4)) if final else 0)
            if length <= 4:
                rows = [row for group in groups for row in group]
                brute = sum(not any(fails(r, x) for r in rows) for x in range(1 << (2*length+5)))
                assert brute == result
                stats["original source assignments"] += 1 << (2*length+5)
    return stats


if __name__ == "__main__":
    print("Ordinary negative and equal-syndrome positive on the same gates", projective_refutation(), flush=True)
    print("Gluing on rotated linear subspaces", linear_bag_laws(), flush=True)
    print("Proper single-corner implication paths", ordinary_width(), flush=True)
