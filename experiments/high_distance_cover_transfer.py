"""Check raw twist periodicity, alternating plat rows and normalized cover maps."""

from itertools import permutations, product


def wreath_tables():
    sym = list(permutations(range(3)))
    group = list(product(range(6), range(6), range(2)))
    index = {g: i for i, g in enumerate(group)}
    smul = [[sym.index(tuple(a[b[i]] for i in range(3))) for b in sym] for a in sym]
    def multiply(x, y):
        a, b, e = x
        c, d, f = y
        if e:
            c, d = d, c
        return index[smul[a][c], smul[b][d], e ^ f]
    mul = [[multiply(a, b) for b in group] for a in group]
    inv = [row.index(0) for row in mul]
    swap = index[0, 0, 1]
    conj = lambda x, y: mul[mul[inv[y]][x]][y]
    return mul, inv, swap, conj


def new_rows(word, bridges, period, prime):
    rows = []
    for letter in word:
        index = abs(letter)
        while ((len(rows) + 1) % 2) == (index % 2):
            rows.append({})
        rows.append({index: (1 if letter > 0 else -1)})
    if len(rows) % 2 == 0:
        rows.append({})
    output = []
    for i, row in enumerate(rows):
        slots = []
        for index in range(2 - i % 2, 2 * bridges, 2):
            e = row.get(index, 0)
            sign = 1 if index % 2 else -1
            a = next(sign * x for x in range(4, 2 * period * prime + 5)
                     if (sign * x - e) % period == 0 and x % prime == 0)
            slots.append((index, a))
        output.append(slots)
    return output


def alternating(rows, bridges):
    columns = list(range(2 * bridges))
    records = [[] for _ in columns]
    for row in rows:
        for index, count in row:
            j = index - 1
            for _ in range(abs(count)):
                u, v = columns[j:j + 2]
                records[u].append(count > 0)
                records[v].append(count < 0)
                columns[j:j + 2] = [v, u]
    for data in records:
        assert data and all(a != b for a, b in zip(data, data[1:]))
    for j in range(0, 2 * bridges, 2):
        assert records[j][0] != records[j+1][0]
        assert records[columns[j]][-1] != records[columns[j+1]][-1]
    return len(rows)


def check():
    mul, inv, swap, conj = wreath_tables()
    size = len(mul)
    elems = range(size)
    color_class = sorted({conj(swap, y) for y in elems})
    period = 24
    step = [(y, conj(x, y)) for x, y in product(elems, repeat=2)]
    powers = [[(x, y) for x, y in product(elems, repeat=2)]]
    for _ in range(period):
        powers.append([step[x * size + y] for x, y in powers[-1]])
    assert powers[-1] == powers[0]
    def run(start, word):
        letters = list(start)
        for j, count in word:
            x, y = letters[j-1:j+1]
            letters[j-1:j+1] = powers[count % period][x * size + y]
        return letters
    trials, counts = 0, []
    for twist in [1, 3, -3, 5, 7, 9]:
        word = [2 * (1 if twist > 0 else -1)] * abs(twist) + [4, 6]
        raw = [(abs(i), 1 if i > 0 else -1) for i in word]
        rows = new_rows(word, 4, period, 5)
        alternating(rows, 4)
        new = [slot for row in rows for slot in row]
        count = 0
        for rest in product(color_class, repeat=3):
            top = [x for x in (swap, *rest) for _ in range(2)]
            original, enriched = run(top, raw), run(top, new)
            assert original == enriched
            count += all(enriched[j] == enriched[j+1] for j in range(0, 8, 2))
            trials += 1
        # The double branched cover of a (2,k) torus knot has cyclic group of order |k|.
        assert count == (3 if twist % 3 == 0 else 1)
        counts.append(count)
    return size ** 2, trials, counts


if __name__ == "__main__":
    pairs, trials, counts = check()
    print(f"{pairs} wreath Hurwitz pairs, {trials} marked plat states, lens-cover counts {counts}")
