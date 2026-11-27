"""Exact checks for exposed residual faces on a Boolean base and a coloring hub."""

from itertools import combinations, product

from exceptional_row_rank import independent


def local_pairs(root):
    return [p for p in product(range(2), repeat=2) if root <= sum(p) <= 1]


def rooted_base(k):
    for a, b in product(range(2), repeat=2):
        for left in product(local_pairs(a), repeat=k):
            for right in product(local_pairs(b), repeat=k):
                word = (a, b) + sum(left+right, ())
                rows = tuple(sum(pair)-b for pair in left) + tuple(sum(pair)-a for pair in right)
                yield word, rows


def rank(directions):
    # The shared elimination helper takes original vectors as rows.
    return len(independent(dict(enumerate(row)) for row in sorted(set(directions))))


def rank_family(k):
    # Include each oriented choice once per syndrome to check the span
    # without needing the full product of private alternatives.
    image = set()
    for a, b in product(range(2), repeat=2):
        p = sorted({sum(pair) for pair in local_pairs(a)})
        q = sorted({sum(pair) for pair in local_pairs(b)})
        for pp in product(p, repeat=k):
            for qq in product(q, repeat=k):
                image.add(tuple(v-b for v in pp) + tuple(v-a for v in qq))
    assert all(sum(y) >= 0 for y in image)
    assert all(min(s[i] for s in image) == -1 and max(s[i] for s in image) == 1
               for i in range(2*k))
    face = {y for y in image if not sum(y)}
    direction = (1,)*k + (-1,)*k
    assert face == {direction, tuple(-a for a in direction), (0,)*(2*k)}
    return rank(image), rank(face)


def check_marked():
    k = 2
    records = list(rooted_base(k))
    face = [(w, s) for w, s in records if sum(s) == 0]
    answers = {w for w, s in records if not any(s)}
    count = 0
    for i, j in combinations(range(len(records[0][0])), 2):
        for x, y in product(range(2), repeat=2):
            pinned = [(w, s) for w, s in face if (w[i], w[j]) == (x, y)]
            want = {w for w in answers if (w[i], w[j]) == (x, y)}
            # Owners in the basis triple (u_0,v_0,1-b).
            got = set()
            for owner in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                candidates = [w for w, _ in pinned if (w[2], w[3], 1-w[1]) == owner]
                got.update(candidates)
            assert got == want
            count += 1
    return len(records), len(face), len(answers), count


def opposite_vectors():
    # In every exact global coloring each edge uses two different colors.
    # Recolor it by each permutation, and flip each single slack in turn.
    counts = 0
    for n in (3, 5):
        edges = [(0, i) for i in range(1, n)] + [(1, 2)]
        orig = [0] + [1+i%2 for i in range(1, n)]
        directions = set()
        for colors in product(range(3), repeat=3):
            if len(set(colors)) != 3:
                continue
            word = [colors[x] for x in orig]
            for i, (u, v) in enumerate(edges):
                for c in range(3):
                    old = int(c != word[u] and c != word[v])
                    load = int(c == word[u]) + int(c == word[v]) + (1-old)
                    directions.add((3*i+c, load-1))
        assert directions == set(product(range(3*len(edges)), (-1, 1)))
        counts += len(directions)
    return counts


if __name__ == '__main__':
    print('Raw and minimal face ranks:', [rank_family(k) for k in range(1, 6)])
    print('Retained words, exposed words, exact words, two-site pins:', check_marked())
    print('Opposite residual units from globally recolored witnesses:', opposite_vectors())
