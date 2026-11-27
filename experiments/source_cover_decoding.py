"""Signed graph recovery, matched parity systems, and lifted source loss."""
from collections import Counter, defaultdict
from itertools import combinations, product

BITS = tuple(product(range(2), repeat=3))


def truths(clause, word):
    return tuple(word[v] ^ polarity for v, polarity in clause)


def or_loss(clauses, word):
    return sum(not any(truths(row, word)) for row in clauses)


def nae_loss(clauses, word):
    return sum(len(set(truths(row, word))) == 1 for row in clauses)


def ternary_loss(clauses, word):
    return sum(sum(truths(row, word)) % 2 == 0 for row in clauses)


def opposite_word(clauses):
    graph = defaultdict(list)
    for row in clauses:
        (u, negative_u), (v, negative_v) = row[:2]
        difference = 1 ^ negative_u ^ negative_v
        graph[u].append((v, difference))
        graph[v].append((u, difference))
    word = {v: None for row in clauses for v, _ in row}
    for root in word:
        if word[root] is not None:
            continue
        word[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v, wanted in graph[u]:
                value = word[u] ^ wanted
                if word[v] is None:
                    word[v] = value
                    stack.append(v)
                elif word[v] != value:
                    return None
    return word


def matched_mates():
    answers = []
    for switched in (False, True):
        clauses = []
        for p in BITS:
            for sheet in range(2):
                # Relabel variables after rewiring. The decoder receives only this list.
                ports = []
                for i in range(3):
                    b = sheet ^ (switched and (p[i] ^ (i == 0)))
                    ports.append(((5 * (2*i + b) + 3) % 6, p[i]))
                clauses.append(tuple(ports))
        decoded = opposite_word(clauses[::-1])
        if switched:
            assert decoded is not None and or_loss(clauses, decoded) == 0
        else:
            assert decoded is None
        words = tuple(product(range(2), repeat=6))
        assert {ternary_loss(clauses, word) for word in words} == {8}
        answers.append(min(or_loss(clauses, word) for word in words))
    assert answers == [2, 0]


def same_parity_rows():
    labels = (4, 5, 6)
    # This fixed-support base includes all eight polarities, paired by complementation.
    sign_lists = [[], []]
    per_copy_costs = [[], []]
    for h in range(8):
        sides = [[], []]
        gauge = [(h & u).bit_count() % 2 for u in labels]
        for p in BITS:
            yes = (1, 0, 0) if sum(p) % 2 else (0, 1, 1)
            rows = []
            for side, signs in enumerate((p, yes)):
                signs = tuple(b ^ a for b, a in zip(signs, gauge))
                sign_lists[side].append(signs)
                row = tuple(enumerate(signs))
                rows.append(row)
                sides[side].append(row)
            assert [v for v, _ in rows[0]] == [v for v, _ in rows[1]]
            assert sum(a for _, a in rows[0]) % 2 == sum(a for _, a in rows[1]) % 2
        for j in range(3):
            assert Counter(row[j] for row in sides[0]) == Counter(row[j] for row in sides[1])
        for side, clauses in enumerate(sides):
            per_copy_costs[side].append(min(or_loss(clauses, word) for word in BITS))
        assert or_loss(sides[1], opposite_word(sides[1])) == 0
    assert Counter(sign_lists[0]) == Counter(sign_lists[1])
    for position in range(8):
        assert Counter(sign_lists[0][position::8]) == Counter(sign_lists[1][position::8])
        assert len(set(sign_lists[0][position::8])) == 8
    assert per_copy_costs == [[1]*8, [0]*8]
    return len(sign_lists[0])


def tag_costs():
    # Actually score the lifted NAE tests before minimizing the private sites.
    tags = []
    for sheet, negated_y, flip_z in product(range(2), repeat=3):
        tags.append(((sheet ^ (1-negated_y), 0),
                     (2+sheet, negated_y), (4+2*negated_y+sheet, flip_z)))
    costs = {}
    for x in product(range(2), repeat=2):
        totals = []
        for yz in product(range(2), repeat=6):
            word = x + yz
            val = nae_loss(tags, word)
            assert val == sum((x[s] != yz[s]) + (x[1-s] == yz[s]) for s in range(2))
            totals.append(val)
        costs[x] = min(totals)
        assert costs[x] == 2 * (x[0] == x[1])
    return costs


def hidden_minority_lifts():
    signs = [p for p in BITS if p[0] == 0]
    costs = tag_costs()
    checked = 0
    for count in range(1, 5):
        for subset in combinations(signs, count):
            old = [tuple(enumerate(p)) for p in subset]
            hard = [tuple((2*i+(sheet ^ bit), 0) for i, bit in row)
                    for row in old for sheet in range(2)]
            achievable = []
            for word in product(range(2), repeat=6):
                corrected = tuple(word[i] for i in range(0, 6, 2))
                native = nae_loss(hard, word) + count * sum(costs[word[i:i+2]] for i in range(0, 6, 2))
                assert native >= 2 * nae_loss(old, corrected)
                if all(word[i] != word[i+1] for i in range(0, 6, 2)):
                    assert native == 2 * nae_loss(old, corrected)
                achievable.append(native)
                checked += 1
            assert min(achievable) == 2 * min(nae_loss(old, word) for word in BITS)
    return checked


if __name__ == '__main__':
    matched_mates()
    print(f"128 matched parity losses, {same_parity_rows()} identical augmented parity rows, "
          f"256 native pin costs and {hidden_minority_lifts()} lifted core words passed")
