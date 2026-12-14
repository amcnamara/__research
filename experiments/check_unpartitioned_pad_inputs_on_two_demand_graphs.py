"""Numbered checks without pad boundaries, colorings before physical lifts."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from random import Random

from check_scattered_common_zeros_across_a_pad_automorphism import instance, N, P
from coloring_to_full_words_from_two_pad_subsets import ColoringRequest
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, dot, units


def small(swap=False):
    perm = Random(280441).sample(range(N), N)
    out = []
    for q in (3, 5):
        order = [j + (10 if j < 10 else -10 if j < 20 else 0)
                 for j in perm] if swap and q == 5 else perm
        H, _ = instance(q, order)
        known = {i for i, j in enumerate(order) if j//10 in P[q][:6]
                 or (j//10 in P[q][6:] and j % 10 == 0)}
        out.append((H, known))
    return 10, out, perm


def join():
    edges = [(i, j) for i, j in combinations(range(17), 2)
             if i < 12 or (j-i) in (1, 4)]
    d = len(edges)
    D, m = d+20, 12
    n = D*m
    perm = Random(7634).sample(range(n), n)
    out = []
    for q in (3, 5):
        print("building", q, flush=True)
        rng = Random(13531+q)
        local = ((0, 2, 3, 4, 5), (1, 6, 7, 8)) if q == 3 else ((0, 4, 6, 8), (1, 2, 9, 10, 7))
        pads = tuple(range(d, d+10)) if q == 3 else tuple(range(d+10, D))
        signs = [rng.choice((-1, 1)) for _ in range(n)]
        W = [(0,)*(i*m)+tuple(int(j in supp) for j in range(m))+(0,)*((D-i-1)*m)
             for i in range(D) for supp in local]
        for layer in [Layer(q, D, units(m)[2:7], 4), Layer(q, D, units(m)[7:], 2)]:
            W.extend(layer.generate([layer.vector(rng.randrange(1, q**5)) for _ in range(D)]))
        old = [tuple((i == v)-(j == v) for i, j in edges)+(0,)*20 for v in range(1, 17)]
        old.append(tuple(int(j >= d and j not in pads) for j in range(D)))
        W.extend(tuple(a for b in row for a in [b]*m) for row in old)

        def hide(row):
            return tuple(row[j]*s % q for j, s in zip(perm, signs))

        H = basis(q, map(hide, W), n)
        assert len(H) == n-len(W)
        known = {i for i, j in enumerate(perm) if j//m in pads[:4]
                 or (j//m in pads[4:] and j%m == 0)}
        print(q, len(H), len(known))
        out.append((H, known))
    return m, out, perm


def read(m, out, clique):
    return ColoringRequest(out[0][0], out[1][0], m, out[0][1], out[1][1], clique=clique)


def short_rank(H, q, known):
    live = [i for i in range(len(H[0])) if i not in known]
    return len(basis(q, (tuple(h[j] for j in live) for h in H), len(live)))


def verify(builder, clique):
    m, out, perm = builder()
    request = read(m, out, clique)
    print("vertices", request.vertices, "edges", request.edges)
    for idx, realization in enumerate((request.three, request.five)):
        a = realization.arm
        part_sizes = Counter(len(ids) for ids, _ in a.parts)
        print(a.q, "constraints", len(a.H), "pad names", len(out[idx][1]),
              "short rank", len(a.W), "components", sorted(part_sizes.items()))
        assert all(len({perm[a.coords[j]]//m for j in ids}) == 1 for ids, _ in a.parts)
        if clique == 12:
            assert len(a.W) == 305 and len(a.keys) == 131
            assert part_sizes == ({4: 147, 5: 141} if a.q == 3 else {4: 141, 5: 147})
            assert len(request.vertices) == 5 and len(request.edges) == 5
            assert set(Counter(i for e in request.edges for i in e).values()) == {2}
            assert all(len(ray) == 3 for ray in a.keys)
        else:
            assert all(len(ray) == 4 for ray in a.keys)
    # Check all candidate colors on the graph returned to the solver.
    checks = total = bad = 0
    digest = sha256()
    for colors in product(range(15-clique), repeat=len(request.vertices)):
        answer = dict(zip(request.vertices, colors))
        expected = all(answer[i] != answer[j] for i, j in request.edges)
        try:
            words = request.answer(answer)
        except ValueError as exc:
            assert not expected and str(exc) == "invalid coloring"
            bad += 1
            continue
        assert expected
        for q, (H, subset), w in zip((3, 5), out, words):
            assert not any(w[j] for j in subset)
            assert all(dot(r, w) % q == 0 for r in H)
            digest.update(bytes(w))
            checks += len(H)
        assert all(x or y for x, y in zip(*words, strict=True))
        back = request.decode(*words)
        assert set(back) == set(answer)
        assert all((answer[i] == answer[j]) == (back[i] == back[j])
                   for i, j in combinations(answer, 2))
        total += 1
    print(total, bad, "checks", checks, "digest", digest.hexdigest())
    return total, bad


def shortfall():
    # The extra lower degree survives at three fully removed pads.
    m, out, perm = join()
    H = out[0][0]
    exact = {i for i, j in enumerate(perm) if 131 <= j//m < 135}
    short = {i for i in exact if perm[i]//m != 134}
    ranks = short_rank(H, 3, exact), short_rank(H, 3, short)
    assert ranks == (311, 318)
    print("four vs three complete", ranks)


if __name__ == "__main__":
    assert verify(small, 3) == (12, 0)
    try:
        read(*small(True)[:2], 3)
    except ValueError as ex:
        print("adverse alignment", ex)
        assert str(ex) == "inconsistent incidence"
    else:
        raise AssertionError("missed the false alignment")
    assert verify(join, 12) == (30, 213)
    shortfall()
