"""Check three field assignments, their collective menus, and actual gap wiring."""

from collections import Counter, defaultdict
from itertools import permutations, product

from rainbow_projective_directions_on_a_complete_nae_image import (
    RAYS, add, chart, naeloss, ray, scale,
)


A, B, SUM, _ = RAYS
POINTS = [v for v in product(range(3), repeat=2) if v != (0, 0)]
INDEPENDENT = [(p, q) for p, q in product(POINTS, repeat=2) if ray(p) != ray(q)]
MIDPOINT = {(p, q): next(v for v in RAYS if v not in (ray(p), ray(q)))
            for p, q in product(POINTS, repeat=2)}
GADGET = [(1, 2, -3), (1, 3, -4), (1, 4, -2)]


def minority(row, menu):
    result = set()
    for item in menu:
        signed = [u if t>0 else -u for u, t in zip(item, row)]
        result.add(next(i for i, bit in enumerate(signed) if signed.count(bit) == 1))
    assert len(result) == 1
    return result.pop()


def templates():
    end_cycle = [scale(-1, B), scale(-1, SUM), add(scale(-1, A), B)]
    return [[A, *end_cycle[j:], *end_cycle[:j]] for j in range(3)]


def transport(template, p, q):
    # For these two-dimensional tables, enumerate all nine coefficients in
    # the canonical endpoint basis. Transport preserves the full linear map.
    s0, p0, w0, q0 = template
    image = {add(scale(u, p0), scale(v, q0)): add(scale(u, p), scale(v, q))
             for u, v in product(range(3), repeat=2)}
    assert len(set(image.values())) == len(image) == 9
    return image[s0], image[w0]


def template_tests():
    expected = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    for j, template in enumerate(templates()):
        for p, q in INDEPENDENT:
            s, w = transport(template, p, q)
            sites = [None, s, p, w, q]
            assert tuple(minority(row, chart(row, sites)) for row in GADGET) == expected[j]
    for x in range(16):
        bits = [(x >> j) & 1 for j in range(4)]
        assert sum(naeloss(row, x) for row in GADGET) == (len(set(bits[1:])) > 1)
    triples = list(product(POINTS, repeat=3))
    for p, q in product(triples, repeat=2):
        for u, v in zip(p, q):
            mid = MIDPOINT[u,v]
            assert mid != ray(u) and mid != ray(v)
    print("144 transported templates; all 262,144 triples of endpoint pairs routed")


PHASES = [(1, a, b) for a,b in product((-1,1), repeat=2)]
FIXED_TEMPLATES = ((1, -1, -1, -1), (1, -1, 1, 1), (1, 1, -1, 1))


def ray_and_signs(values):
    u = ray(values[0])
    assert all(ray(v) == u for v in values)
    return u, tuple(1 if v == u else -1 for v in values)


def phase(signs):
    return tuple(signs[0]*v for v in signs)


def common_mid(p, q):
    u, a = ray_and_signs(p)
    v, b = ray_and_signs(q)
    mid = next(x for x in RAYS if x not in (u, v))
    signs = next(s for s in PHASES if s not in (phase(a), phase(b)))
    return [scale(t, mid) for t in signs]


def common_segment(p, q):
    u, alpha = ray_and_signs(p)
    v, beta = ray_and_signs(q)
    relative = tuple(a*b for a,b in zip(alpha,beta))
    assert u != v and phase(alpha) != phase(beta)
    for perm in permutations(FIXED_TEMPLATES):
        for correction in (-1, 1):
            if tuple(correction*row[1]*row[3] for row in perm) != relative:
                continue
            gs, gw = transport(RAYS, u, scale(correction,v))
            pairs = []
            for j, (s0, p0, w0, q0) in enumerate(perm):
                scalar = alpha[j]*p0
                assert scale(scalar*p0, u) == p[j]
                assert scale(scalar*q0*correction, v) == q[j]
                pairs.append((scale(scalar*s0, gs), scale(scalar*w0, gw)))
            return pairs
    raise AssertionError("no common transform")


def common_ray_tests():
    ends = [tuple(scale(sign,u) for sign in signs) for u in RAYS
            for signs in product((-1,1), repeat=3)]
    count = 0
    for p,q in product(ends, repeat=2):
        mid = common_mid(p,q)
        for end in (p,q):
            u, alpha = ray_and_signs(end)
            v, beta = ray_and_signs(mid)
            assert u != v and phase(alpha) != phase(beta)
        u, alpha = ray_and_signs(p)
        v, beta = ray_and_signs(q)
        if u == v or phase(alpha) == phase(beta):
            continue
        pairs = common_segment(p,q)
        ray_and_signs([sw[0] for sw in pairs])
        ray_and_signs([sw[1] for sw in pairs])
        for row in GADGET:
            seen = set()
            for j, (s,w) in enumerate(pairs):
                seen.add(minority(row, chart(row,[None,s,p[j],w,q[j]])))
            assert seen == {0,1,2}
        count += 1
    assert count == 576
    print("1,024 shared-ray endpoint routes and 576 full shared-ray segment tables")


def build(rows, common=False):
    lifts, work, gadgets, links = [[None] for _ in range(3)], [], [], []
    groups = defaultdict(list)
    def site(values):
        for z, v in zip(lifts, values):
            z.append(v)
        return len(lifts[0])-1
    for row in rows:
        new = []
        for port, literal in enumerate(row):
            sg = 1 if literal>0 else -1
            if common:
                signs = ((1,-1,1),(-1,1,1),(1,1,1))
                values = [scale(sg*s[port], (A,B,SUM)[port]) for s in signs]
            else:
                values = [scale(sg, (A, B, SUM)[(port+j)%3]) for j in range(3)]
            i = site(values)
            groups[abs(literal)].append(i)
            new.append(i*sg)
        work.append(tuple(new))
    for group in groups.values():
        if len(group)<2:
            continue
        original_pairs = list(zip(group, group[1:]))
        if len(group)>2:
            original_pairs.append((group[-1], group[0]))
        for i, j in original_pairs:
            links.append((i, j))
            if common:
                mid = site(common_mid([z[i] for z in lifts], [z[j] for z in lifts]))
            else:
                mid = site([MIDPOINT[z[i], z[j]] for z in lifts])
            for p, q in [(i, mid), (mid, j)]:
                if common:
                    pairs = common_segment([z[p] for z in lifts], [z[q] for z in lifts])
                else:
                    pairs = [transport(t, z[p], z[q]) for t, z in zip(templates(), lifts)]
                s = site([sw[0] for sw in pairs])
                w = site([sw[1] for sw in pairs])
                gadgets.extend([(s,p,-w), (s,w,-q), (s,q,-p)])
    if common:
        for i in range(1,len(lifts[0])):
            ray_and_signs([z[i] for z in lifts])
    out = work+gadgets
    assert len(out) <= 19*len(rows)
    assert len({tuple(sorted(map(abs, row))) for row in out}) == len(out)
    assert max(Counter(abs(t) for row in out for t in row).values()) <= 5
    for row in out:
        menus = [chart(row,z) for z in lifts]
        assert {minority(row, menu) for menu in menus} == {0,1,2}
        union = set.union(*menus)
        assert union == {b for b in product((-1,1), repeat=3)
                         if len({x*(1 if t>0 else -1) for x,t in zip(b,row)}) == 2}
    return out, work, links, groups, len(lifts[0])-1


def fixtures(common=False):
    # This gives a genuine old consistency link and enough qubits for full enumeration.
    rows = [(1, 2, 3), (-1, 4, -5)]
    out, work, links, groups, n = build(rows, common)
    nclone = 3*len(rows)
    minima = {}
    for word in range(1 << n):
        loss = sum(naeloss(row, word) for row in out)
        key = word % (1 << nclone)
        minima[key] = min(minima.get(key, len(out)), loss)
    for word, best in minima.items():
        broken = sum(((word >> (i-1)) ^ (word >> (j-1))) & 1 for i,j in links)
        assert best == sum(naeloss(row, word) for row in work)+broken
    assert min(minima.values()) == 0
    # Four different signs on one scope reject every old word precisely once.
    rows = [(1, 2*x, 3*y) for x,y in product((-1,1), repeat=2)]
    out, work, links, groups, n = build(rows, common)
    optimum = len(out)
    for word in range(1 << 12):
        loss = sum(naeloss(row, word) for row in work)
        loss += sum(((word >> (i-1)) ^ (word >> (j-1))) & 1 for i,j in links)
        rounded = sum(1 << (k-1) for k,group in groups.items()
                      if 2*sum((word >> (i-1)) & 1 for i in group) > len(group))
        rounded_loss = sum(naeloss(row,rounded) for row in rows)
        assert rounded_loss == 1 and 2*rounded_loss <= 4*loss
        optimum = min(optimum, loss)
    assert optimum == 1
    print("verified rowwise menus, 64 exact clone fibers on YES and 4,096 clone words on NO")


if __name__ == "__main__":
    template_tests()
    fixtures()
    common_ray_tests()
    fixtures(common=True)
