"""Exact finite forest laws and shared-seed controls for the balanced projection verifier."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product

from balanced_projection_residual import LABELS, WORDS, distance


# Vertices 0 and 1 are the two identical clauses. Vertices 2, 3, 4 are Boolean.
EDGES = tuple((c, j+2) for c in range(2) for j in range(3))


def forest_order(mask):
    adjacency = [[] for _ in range(5)]
    for i, (u, v) in enumerate(EDGES):
        if mask & (1 << i):
            adjacency[u].append(v)
            adjacency[v].append(u)
    seen = set()
    order = []
    for root in range(5):
        if root in seen:
            continue
        seen.add(root)
        queue = [(None, root)]
        for parent, v in queue:
            order.append((parent, v))
            for u in adjacency[v]:
                if u == parent:
                    continue
                if u in seen:
                    return None
                seen.add(u)
                queue.append((v, u))
    return order


def forest_atom(order, suggestions, bits):
    probability = Fraction(1)
    for parent, vertex in order:
        if parent is None:
            probability /= 10 if vertex < 2 else 2
        elif vertex < 2:
            j = parent-2
            if suggestions[vertex][j] != bits[j]:
                return Fraction(0)
            probability /= 5
        elif suggestions[parent][vertex-2] != bits[vertex-2]:
            return Fraction(0)
    return probability


def check_forests():
    forest_checks = atom_checks = missing_pair_checks = reconciled_atoms = 0
    pair_probabilities = set()
    for signs in ((0, 0, 0), (1, 0, 1)):
        projections = [tuple(bit ^ sign for bit, sign in zip(label, signs)) for label in LABELS]
        for mask in range(1 << len(EDGES)):
            order = forest_order(mask)
            if order is None:
                continue
            forest_checks += 1
            # Each of the three variables has degree two and hence a unique disjoint pair.
            missing = [j for j in range(3) if not (mask & (1 << j) and mask & (1 << (3+j)))]
            disjoint_disagreements = [Fraction(0) for _ in range(3)]
            raw_mean = reconciled_mean = total = Fraction(0)
            for labels in product(range(10), repeat=2):
                left, right = (projections[i] for i in labels)
                disagree = [a != b for a, b in zip(left, right)]
                optimal = min(distance(left, x) + distance(right, x) for x in WORDS)
                assert optimal == sum(disagree)
                for bits in WORDS:
                    probability = forest_atom(order, (left, right), bits)
                    raw = distance(left, bits) + distance(right, bits)
                    matched = all((left, right)[c][v-2] == bits[v-2]
                                  for i, (c, v) in enumerate(EDGES) if mask & (1 << i))
                    assert probability == (Fraction(2**mask.bit_count(), 800) if matched else 0)
                    atom_checks += 1
                    if not probability:
                        continue
                    assert raw >= optimal >= sum(disagree[j] for j in missing)
                    # If clause symbols may subsequently be changed, taking the left
                    # suggestion on a majority tie is optimal and satisfies both copies.
                    assert distance(left, left) + distance(right, left) == optimal
                    assert 2*min(distance(row, left) for row in projections) == 0
                    reconciled_atoms += 1
                    total += probability
                    raw_mean += probability * raw
                    reconciled_mean += probability * optimal
                    for j in missing:
                        disjoint_disagreements[j] += probability * disagree[j]
            assert total == 1
            for j in missing:
                assert disjoint_disagreements[j] >= Fraction(2, 5)
                pair_probabilities.add(disjoint_disagreements[j])
                missing_pair_checks += 1
            assert raw_mean >= reconciled_mean == sum(disjoint_disagreements)
            assert reconciled_mean >= Fraction(2*len(missing), 5)
    assert pair_probabilities == {Fraction(12, 25), Fraction(1, 2)}
    return forest_checks, atom_checks, reconciled_atoms, missing_pair_checks


def seed_rows(in_port, out_port, signs):
    """Return both suggested output bits, indexed by one shared uniform seed."""
    left_tail, right_tail = sorted({0, 1, 2} - {in_port})
    pairs = (((0, 1), (0, 0)), ((0, 1), (0, 1)), ((1, 0), (0, 0)),
             ((1, 0), (1, 0)), ((1, 1), (1, 1)))
    by_pattern = defaultdict(list)
    for index, row in enumerate(LABELS):
        by_pattern[row[in_port], row[left_tail], row[right_tail]].append(index)
    selected = [[], []]
    rows = []
    for choices in pairs:
        outputs = []
        for variable_input in range(2):
            literal_input = variable_input ^ signs[in_port]
            label = by_pattern[literal_input, *choices[literal_input]].pop()
            selected[variable_input].append(label)
            outputs.append(LABELS[label][out_port] ^ signs[out_port])
        rows.append(outputs)
    for b in (0, 1):
        assert Counter(selected[b]) == Counter(
            i for i, row in enumerate(LABELS) if row[in_port] ^ signs[in_port] == b)
    switches = [{k for k in range(5) if LABELS[selected[0][k]][p] !=
                 LABELS[selected[1][k]][p]} for p in (left_tail, right_tail)]
    assert all(len(s) == 1 for s in switches) and switches[0].isdisjoint(switches[1])
    assert sum(row[0] != row[1] for row in rows) == 1
    return rows


def check_two_step_seeds():
    transitions = [seed_rows(p, q, signs) for p, q in permutations(range(3), 2)
                   for signs in WORDS]
    checks = 0
    for first, second in product(transitions, repeat=2):
        unresolved = 0
        for a, b in product(range(5), repeat=2):
            outputs = [second[b][first[a][input_bit]] for input_bit in (0, 1)]
            unresolved += outputs[0] != outputs[1]
            checks += 1
        assert Fraction(unresolved, 25) == Fraction(1, 25)
    return len(transitions), len(transitions)**2, checks


if __name__ == "__main__":
    print("Signed forests, atoms, supported reconciliations, missing pairs:", *check_forests())
    print("One-step maps, two-step maps, coupled seed pairs:", *check_two_step_seeds())
