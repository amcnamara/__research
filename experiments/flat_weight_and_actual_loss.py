"""Exact weight/loss fibers, marked-field identities and loss-preserving swaps."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from signed_expander_passive_escape import regular_double


def tiny_fibers():
    n, edges = regular_double(2)
    h = n // 2
    fibers = defaultdict(list)
    for word in range(1 << n):
        j = word.bit_count()
        f = sum(((word >> u) ^ (word >> v)) & 1 == 0 for u, v in edges)
        inside = sum((word >> u) & (word >> v) & 1 for u, v in edges)
        assert f == 9*(h-j) + 2*inside
        fibers[j, f].append(word)
    for j in range(h+1):
        face = fibers[j, 9*(h-j)]
        assert all(not any((w >> u) & (w >> v) & 1 for u, v in edges) for w in face)
    assert len(fibers[h, 0]) == 2
    return n, fibers


def field_controls(n, fibers):
    # For a partially revealed sign field, verify the partition martingale
    # calculation exactly, including nonproduct and singleton supports.
    factor = F(9, 8)
    checks = 0
    for bucket in fibers.values():
        def visit(i, weights):
            nonlocal checks
            if i == n:
                return sum(weights) / len(bucket)
            current = sum(weights)
            p = sum(w for x, w in zip(bucket, weights) if (x >> i) & 1) / current
            plus = [w * (factor if (x >> i) & 1 else 1) for x, w in zip(bucket, weights)]
            minus = [w / (factor if (x >> i) & 1 else 1) for x, w in zip(bucket, weights)]
            gain = sum(plus)*sum(minus) / current**2
            assert gain == 1 + p*(1-p)*(factor+1/factor-2) >= 1
            checks += 1
            return visit(i+1, plus) * visit(i+1, minus)
        geometric_product = visit(0, [F(1)]*len(bucket))
        assert geometric_product >= 1
        assert (geometric_product > 1) == (len(bucket) > 1)
    return checks


def defect_cells(side):
    n, edges = regular_double(side)
    h = n // 2
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    checks = 0
    for d in (n//20, n//13, n//12):
        for smaller in (0, 1, d//2):
            larger = d - smaller
            for swap, overlap in product((0, 1), range(9) if smaller else (0,)):
                small_layer = set(range(swap*h, (swap+1)*h))
                other = set(range((1-swap)*h, (2-swap)*h))
                root = swap*h + side + 1  # the base site (1,1) in either layer
                assert len(adj[root]) == 9
                fixed = set(sorted(adj[root])[:overlap])
                if smaller:
                    forbidden = {root} | set().union(*(adj[v] for v in fixed))
                    small = {root} | set(sorted(small_layer-forbidden)[:smaller-1])
                else:
                    small = set()
                available = other - set().union(*(adj[v] for v in small))
                extra = larger - overlap
                assert len(small) == smaller and len(available) >= extra >= 0
                for extension in (sorted(available)[:extra], sorted(available, reverse=True)[:extra]):
                    defect = small | fixed | set(extension)
                    word = {x for x in range(n) if (x < h) ^ (x in defect)}
                    f = sum((u in word) == (v in word) for u, v in edges)
                    j = len(word)
                    assert f == 9*d - 2*overlap
                    assert d >= F(f, 9) and d-2 < F(f, 9) and (d-h+j) % 2 == 0
                    checks += 1
                if n >= 2000:
                    assert comb(len(available), extra) >= 2**(n//50)
    return checks


def directed_tube(side):
    n, edges = regular_double(side)
    h, j = n//2, n//64
    t = j//4
    rng = Random(side)
    comparisons = 0
    present = off_face = 0
    for small in range(j//64+1):
        ratio = F(comb(j-10*small, t)*comb(h-small-9*j, t), comb(small+t, t)*comb(h, t))
        assert ratio >= 2**t
        samples = [set(rng.sample(range(h, n), small)) for _ in range(4)]
        for right in samples:
            left = set(rng.sample(range(h), j-small))
            if right:
                # Force an instance genuinely off the independent-set face.
                u = next(u for u, v in edges if v in right)
                if u not in left:
                    left.remove(min(left))
                    left.add(u)
            bad_left = {u for u, v in edges if v in right}
            bad_right = {v for u, v in edges if u in left}
            erase = set(rng.sample(sorted(left-bad_left), t))
            insert = set(rng.sample(sorted(set(range(h,n))-right-bad_right), t))
            new_left, new_right = left-erase, right | insert
            internal = sum(u in left and v in right for u, v in edges)
            assert internal == sum(u in new_left and v in new_right for u, v in edges)
            assert len(new_left)+len(new_right) == j and len(new_right) == small+t
            present += 1
            off_face += internal > 0
        comparisons += 1
    return comparisons, present, off_face


def path_observable(n, fibers):
    _, edges = regular_double(2)
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    color = {0: 1}
    queue = [0]
    while queue:
        a = queue.pop()
        for b in adj[a]:
            if b not in color:
                color[b] = 1 ^ color[a]
                queue.append(b)
            assert color[b] == 1 ^ color[a]
    path = [0]
    for a in sorted(v for v in color if color[v]):
        path.append(path[-1] | (1 << a))
    h = len(path) - 1
    assert h == n//2 and path[-1] in fibers[h, 0]
    path_set = set(path)
    label = {x: (j, f, int(x in path_set)) for (j, f), words in fibers.items() for x in words}
    checks = 0
    for base in (2, 7, 13):
        # Arbitrary unequal positive atom weights exercise the exact within-cell normalization.
        weights = {x: base**((7*x+3) % 19) for x in label}
        sums = Counter()
        for x, w in weights.items():
            sums[label[x]] += w
        nu = {x: F(w, len(sums)*sums[label[x]]) for x, w in weights.items()}
        current = 0
        for a, b in zip(path, path[1:]):
            assert current == a and (a ^ b).bit_count() == 1
            for x in nu:
                y = b if x == a else a if x == b else x
                assert nu[x] == nu[y]
                checks += 1
            current = b
        assert current == path[-1]
        hitting = [h*(h+1)-j*(j+1) for j in range(h+1)]
        for i in range(h):
            assert nu[path[i]] / 2 == nu[path[i+1]] / 2
            assert hitting[i] == 1 + F(hitting[max(0,i-1)] + hitting[i+1], 2)
        assert hitting[-1] == 0
    return checks, h, hitting[0]


if __name__ == "__main__":
    n, fibers = tiny_fibers()
    face_sizes = [len(fibers[j, 9*(n//2-j)]) for j in range(n//2+1)]
    print(f"Nonempty weight/loss cells: {len(fibers)}; independent face sizes: {face_sizes}")
    print(f"Exact conditional log-partition product identities: {field_controls(n, fibers)}")
    print(f"Augmented-law transposition checks, scheduled steps and mean time: {path_observable(n, fibers)}")
    print(f"Literal defect-set words at sides 32 and 64: {[defect_cells(s) for s in (32, 64)]}")
    print(f"Swap-count bounds, actual swaps, off-face cases: {[directed_tube(s) for s in (32, 64, 96)]}")
