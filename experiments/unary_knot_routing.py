"""Inspect every raw Hurwitz arc in physical block exchanges of selected A5 registers."""

from itertools import combinations, product
from random import Random

from marked_twist_certificates import C, crossing, table


def closure(generators):
    seen, queue = {0}, [0]
    for a in queue:
        for g in generators:
            b = table[a][g]
            if b not in seen:
                seen.add(b)
                queue.append(b)
    return seen


def prod_group(elements):
    result = 0
    for x in elements:
        result = table[result][x]
    return result


def templates():
    c = C[0]
    klein = [a for a in C if table[a][c] == table[c][a]]
    assert len(klein) == 3 and all(table[a][b] == table[b][a] for a in klein for b in klein)
    anchors = next(triple for triple in combinations(C, 3) if len(closure(triple)) == 60)
    g, h = next((g, h) for g, h in combinations(anchors, 2) if table[g][h] != table[h][g])
    registers = []
    for chart in range(4):
        symbols = []
        for value in klein:
            pairs = (c, value, *anchors, g, h, c if chart != 2 else h, c)
            symbol = [x for pair in pairs for x in (pair, pair)]
            if chart == 3:
                inner_pairs = (value, *anchors, g, h, c, c)
                symbol = [c] + [x for pair in inner_pairs for x in (pair, pair)] + [c]
            if chart in (1, 2):
                # Apply the pure square across the designated g,h pair boundary.
                start = 2 * (2 + len(anchors)) + 1
                for _ in range(2):
                    symbol[start:start+2] = crossing(*symbol[start:start+2], 1)
            assert prod_group(symbol) == 0 and len(closure(symbol)) == 60
            assert symbol[0] == symbol[-1] == c
            assert all(symbol[i] == symbol[i+1] for i in range(0, len(symbol), 2)) == (chart == 0)
            assert all(symbol[i] == symbol[i+1] for i in range(1, len(symbol)-1, 2)) == (chart == 3)
            symbols.append(tuple(symbol))
        registers.append(symbols)
    return registers


def block_letters(length):
    # Bubble each member of the right register to its new left-hand position.
    return [k + 1 for j in range(length) for k in range(length + j - 1, j - 1, -1)]


def check_route(left, right, inverse):
    n = len(left[0])
    word = block_letters(n)
    if inverse:
        word = [-g for g in reversed(word)]
    states = {(a, b): list(left[a] + right[b]) for a, b in product(range(3), repeat=2)}
    constants = unary = 0
    for g in word:
        j = abs(g)-1
        for state in states.values():
            state[j:j+2] = crossing(*state[j:j+2], 1 if g > 0 else -1)
        for slot in (j, j+1):
            values = {(a, b): state[slot] for (a,b), state in states.items()}
            ignores_a = all(values[a,b] == values[0,b] for a,b in values)
            ignores_b = all(values[a,b] == values[a,0] for a,b in values)
            assert ignores_a or ignores_b
            constants += ignores_a and ignores_b
            unary += ignores_a != ignores_b
    for (a, b), state in states.items():
        assert tuple(state) == right[b] + left[a]
    return constants, unary


def check_closure(blocks, width):
    """An arbitrary block shift preserves the internal top matching."""
    total = blocks * width
    perm = [((i // width + 1) % blocks) * width + i % width for i in range(total)]
    adjacent = {tuple(sorted((perm[i], perm[i+1]))) for i in range(0, total, 2)}
    edges = adjacent | {tuple(sorted((i, (i+1) % total))) for i in range(1, total, 2)}
    visited = {0}
    while True:
        old = len(visited)
        for x, y in edges:
            if x in visited or y in visited:
                visited.update((x, y))
        if len(visited) == old:
            break
    assert len(visited) == total


def check_unmarked_action():
    rng = Random(57)
    cases = 0
    for _ in range(25):
        data = []
        for _block in range(2):
            half = rng.choices(C, k=4)
            data.append(half + half[::-1])
        for sign in (1, -1):
            word = block_letters(8)
            if sign == -1:
                word = [-g for g in reversed(word)]
            state = data[0] + data[1]
            for g in word:
                i = abs(g)-1
                state[i:i+2] = crossing(*state[i:i+2], 1 if g > 0 else -1)
            assert state == data[1] + data[0]
            cases += 1
    return cases


if __name__ == '__main__':
    registers = templates()
    totals = [0, 0]
    cases = 0
    for a, b, inverse in product(registers, registers, (False, True)):
        const, nonconst = check_route(a, b, inverse)
        totals[0] += const
        totals[1] += nonconst
        cases += 1
    for count in range(2, 12):
        check_closure(count, len(registers[0][0]))
    print('chart pairs and directions', cases)
    print('raw outgoing arc color tables, constant and unary nonconstant', totals)
    print('block size and closure checks', len(registers[0][0]), 10)
    print('arbitrary identity-boundary packet pairs and directions', check_unmarked_action())
