"""Check the signed Fourier Gram and the actual named singleton measurement lift."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from check_magic_square_rows_in_the_folded_pivot_test import guarded, square_contexts
from check_many_nonsignalling_answers_on_the_expanding_guarded_print import (
    cubic_torus, gate_semantics, giant_law,
)
from expanding_the_clause_walk_by_rewiring_unused_helpers import split_occurrences_on_expander


def short_characters(rows, cap, degree):
    moments = {0: 1}
    for size in range(1, cap + 1):
        for selected in combinations(rows, size):
            boundary, sign = 0, 1
            for mask, phase in selected:
                boundary ^= mask
                sign *= phase
            if boundary.bit_count() <= 2 * degree:
                assert moments.setdefault(boundary, sign) == sign
    return moments


def signed_blocks(moments, masks):
    membership = {}
    for root in masks:
        if root in membership:
            continue
        for mask in masks:
            value = moments.get(mask ^ root, 0)
            if value:
                membership[mask] = root, value
    for left in masks:
        a, x = membership[left]
        for right in masks:
            b, y = membership[right]
            if moments.get(left ^ right, 0) != (x * y if a == b else 0):
                return None
    return membership


def character_controls():
    edges, _ = cubic_torus(4)
    rows = [(sum(1 << i for i, edge in enumerate(edges) if v in edge),
             -1 if v == 0 else 1) for v in range(32)]
    # The product of all literal equations has left side +1 and right side -1.
    assert all(sum(bool(mask & (1 << i)) for mask, _ in rows) == 2
               for i in range(len(edges)))
    masks = [sum(1 << i for i in sites) for size in range(3)
             for sites in combinations(range(len(edges)), size)]
    insufficient = short_characters(rows, 2, 2)
    assert signed_blocks(insufficient, masks) is None
    moments = short_characters(rows, 4, 2)
    labels = signed_blocks(moments, masks)
    assert labels is not None
    assert all(moments[row] == spin for row, spin in rows)
    rng = Random(41999)
    for _ in range(80):
        selected = rng.choices(masks, k=40)
        coeffs = [complex(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in selected]
        sums = defaultdict(complex)
        for mask, c in zip(selected, coeffs):
            label, sign = labels[mask]
            sums[label] += sign * c
        quadratic = sum(x.conjugate() * y * moments.get(s ^ t, 0)
                        for s, x in zip(selected, coeffs) for t, y in zip(selected, coeffs))
        assert quadratic == sum(c.real**2 + c.imag**2 for c in sums.values())
    return len(masks), len(masks)**2, len(set(v[0] for v in labels.values())), 80


def walsh(values):
    transformed = list(values)
    step = 1
    while step < len(transformed):
        for start in range(0, len(transformed), 2 * step):
            for i in range(start, start + step):
                a, b = transformed[i], transformed[i + step]
                transformed[i], transformed[i + step] = a + b, a - b
        step *= 2
    return transformed


def native_controls():
    edges, raw = cubic_torus(4)
    source = guarded(raw, square_contexts())
    clauses, groups = split_occurrences_on_expander(source.rows)
    functions = gate_semantics(raw)
    clone = {name: old for old, names in groups.items() for name in names}
    count = len(source.rows)

    def bit(name, word):
        if name > 3 * count:
            return 0
        kind, args = functions[clone[name]]
        if kind == "zero":
            return 0
        if kind == "bit":
            return (word >> args[0]) & 1
        return int(not any(((word >> abs(lit)) & 1) == (lit > 0) for lit in args))

    def evaluate(row, word):
        clause = clauses[row]
        values = tuple(bit(abs(lit), word) for lit in clause)
        failed = not any(value == (lit > 0) for value, lit in zip(values, clause))
        return (tuple(int(lit > 0) for lit in clause) if failed else values), failed

    bases, bad_rows, selected_names = [], [], set()
    for j, old in enumerate(raw):
        names = sorted(map(abs, old))
        if selected_names.intersection(names):
            continue
        false_word = sum(1 << abs(lit) for lit in old if lit < 0)
        failing = [row for row in range(96*j, 96*(j+1)) if evaluate(row, false_word)[1]]
        assert len(failing) == 1
        bases.append(j)
        bad_rows.append(failing[0])
        selected_names.update(names)
        if len(bases) == 3:
            break
    assert len(selected_names) == 9
    names = sorted(selected_names)
    words = [sum(((x >> i) & 1) << name for i, name in enumerate(names))
             for x in range(1 << len(names))]
    law = giant_law(edges, sum(1 << v for v in names))
    assert law is not None
    support = [x for x, word in enumerate(words)
               if all((word & mask).bit_count() % 2 == b for mask, b in law)]
    assert 0 < len(support) < len(words)
    allowed = set(support)
    shared = [abs(clauses[row][0]) for row in bad_rows]
    # The actual two numbered clone implications contain this same name.
    questions = [tuple(bad_rows), tuple(count + 2*(v-1) for v in shared),
                 tuple(count + 2*(v-1)+1 for v in shared), (bad_rows[0],)*3]
    values = []
    repairs = 0
    for question in questions:
        answers = []
        for x, word in enumerate(words):
            atoms = []
            for row in question:
                atom, repaired = evaluate(row, word)
                assert any(b == (lit > 0) for b, lit in zip(atom, clauses[row]))
                if repaired:
                    assert x not in allowed
                    repairs += 1
                atoms.append(atom)
            answers.append(tuple(atoms))
        values.append(answers)
    for x in support:
        for copy, v in enumerate(shared):
            observed = []
            for question, answers in zip(questions[:3], values[:3]):
                col = next(i for i, lit in enumerate(clauses[question[copy]]) if abs(lit) == v)
                observed.append(answers[x][copy][col])
            assert len(set(observed)) == 1
        assert len(set(values[3][x])) == 1
    assert repairs > 0

    # Character signs and cosets come independently from the literal affine support.
    all_words = len(words)
    law_transform = walsh([int(x in allowed) for x in range(all_words)])
    nonzero = [(s, val//len(support)) for s, val in enumerate(law_transform) if val]
    assert all(abs(val) == len(support) for val in law_transform if val)
    labels = {}
    for root in range(all_words):
        if root not in labels:
            labels.update({root ^ s: (root, sign) for s, sign in nonzero})

    one = (1 << all_words) - 1
    masks = []
    for answers in values:
        outcomes = defaultdict(int)
        for x, atom in enumerate(answers):
            outcomes[atom] |= 1 << x
        assert sum(mask.bit_count() for mask in outcomes.values()) == all_words
        masks.append(tuple(outcomes.values()))
    rng = Random(80943)
    histories = [one, 0]
    for _ in range(160):
        length = rng.randrange(1, 5)
        questions_read = rng.choices(range(len(masks)), k=length)
        seed = rng.randrange(all_words)
        atoms = [next(a for a in masks[i] if a & (1 << seed)) for i in questions_read]
        if rng.randrange(4) == 0:
            atoms[-1] = rng.choice(masks[questions_read[-1]])
        word = one
        for atom in atoms:
            word &= atom
        assert word == (word & atoms[0])
        histories.append(word)
    weights = sum(1 << x for x in support)
    features = {}
    for history in set(histories):
        coefficients = walsh([(history >> x) & 1 for x in range(all_words)])
        vector = defaultdict(int)
        for s, c in enumerate(coefficients):
            root, sign = labels[s]
            vector[root] += c * sign
        features[history] = dict(vector)
    for left, right in product(histories, repeat=2):
        literal = (left & right & weights).bit_count()
        row, col = features[left], features[right]
        dot = sum(v * col.get(i, 0) for i, v in row.items())
        assert dot * len(support) == literal * all_words**2
    return len(clauses), len(support), repairs, len(histories)**2


if __name__ == "__main__":
    print("Character indices, checked Gram entries, signed blocks and complex forms", character_controls())
    print("Native clauses, supported nine-bit words, fallback invocations and word Gram entries",
          native_controls())
