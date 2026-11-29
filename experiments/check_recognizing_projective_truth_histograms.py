"""Challenge the fractional-scope proof and recognize its original literal native law."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_reprinting_ordinary_loss_at_binary_rank import profile
from check_sat_loss_at_five_row_junctions import print_native
from projective_line_native_profiles import ProjectiveLines
from recognizing_projective_truth_histograms import recognize_projective_profile
from reprinting_ordinary_loss_at_binary_rank import OrdinaryRankPrint
from residual_loss_after_xor_extraction import walsh_eighths
from sampling_separable_native_loss import active_bits


def corner(scope, values):
    return tuple(-v if b else v for v,b in zip(scope, values))


def fractional_prints():
    singles = []
    for i,j,k in product(range(2), repeat=3):
        singles.append(corner((1+i, 3+j, 5+k), (i^j, j^k, 1^i^k)))
    # Two forbidden corners with a fixed light literal give opposite unary and
    # pair terms. Balance their signs both along the cycle and across light sites.
    halves = []
    for i in range(4):
        for j in range(4):
            scope = (i+1, 5+j, 5+(j+1)%4)
            fixed = (i+j)%2
            for bit in range(2):
                halves.append(corner(scope, (fixed, bit, 1^fixed^bit)))
    results = []
    for rows, n, multiplicity in ((singles, 6, 1), (halves, 8, 2)):
        scope_counts = Counter(tuple(sorted(map(abs,row))) for row in rows)
        coeff = walsh_eighths(rows, {i:1 << i for i in range(1,n+1)})
        assert all(mask.bit_count() == 3 for mask in coeff if mask)
        assert set(scope_counts.values()) == {multiplicity}
        h = Counter()
        for x in range(1 << n):
            cost = sum(Q(m,4)*(sum(x >> (i-1) & 1 for i in scope)%2)
                       for scope,m in scope_counts.items())
            counts = profile(rows,x)
            assert cost == counts[0]
            assert counts == (cost, 3*(len(rows)//4-cost), 3*cost, len(rows)//4-cost)
            h[int(cost)] += 1
        results.append((n,len(rows),multiplicity,sorted(h.items())))
    return results


def modular_controls():
    squares = tuple(v for v in product((0,3),repeat=4) if (v[0]-v[1]-v[2]+v[3])%4==2)
    assert squares == ((0,3,3,0),(3,0,0,3))
    options = [v for v in product((0,1,4),repeat=4) if sum(v)%4 in (0,3)]
    assert all(v.count(1) in (0,3,4) for v in options)
    masks = pairs = 0
    for n in range(2,7):
        edges = list(combinations(range(n),2))
        for mask in range(1 << len(edges)):
            if mask.bit_count()%2:
                continue
            graph = [edges[i] for i in active_bits(mask)]
            if any(sum(v in edge for edge in graph)%2 for v in range(n)):
                continue
            masks += 1
            pertinent = []
            for x in range(1 << n):
                crossing = [((x >> a) ^ (x >> b)) & 1 for a,b in graph]
                assert sum(crossing)%2 == 0
                if len(set(crossing)) <= 1:
                    pertinent.append(x)
                else:
                    assert min(sum(crossing), len(crossing)-sum(crossing)) >= 2
            for x,y in product(pertinent, repeat=2):
                polar = sum(((x>>a & 1)*(y>>b & 1)) ^ ((x>>b & 1)*(y>>a & 1)) for a,b in graph)%2
                assert polar == 0
                pairs += 1
    for s in range(7,100):
        p = (1 << s)-1
        d, light = p//2, p-2*s
        assert light-2+Q(d,2) > 2*d and light-1 > d and light-1 > 2*s
        assert s*d < (s+1)*(d-2)
    return len(squares), len(options), masks, pairs


def scalar_control():
    g = ProjectiveLines(3)
    original = g.raw_rows()
    compact = OrdinaryRankPrint(original)
    assert compact.width == 4 and len(original) == len(compact.rows)
    scalar_equal = full_different = 0
    for x in range(1 << g.points):
        y,_ = compact.compress(x)
        a,b = profile(original,x), profile(compact.rows,y)
        assert a[0] == b[0]
        scalar_equal += 1
        full_different += a != b
    assert full_different
    return scalar_equal, full_different


def literal_recognition():
    rng = Random(8271)
    g = ProjectiveLines(7)
    signs = g.syndrome(rng.getrandbits(g.points))
    raw = g.raw_rows(signs)
    names = list(range(1,g.order))
    rng.shuffle(names)
    rows = [tuple(rng.sample([names[abs(v)-1] if v > 0 else -names[abs(v)-1] for v in row],3))
            for row in raw]
    rng.shuffle(rows)
    scored = 0
    for dec in (False,True):
        model = recognize_projective_profile(rows,7,decorated=dec)
        assert model is not None and model.minimum == 0
        _,_,blocks = print_native(rows,dec)
        minimum = model.minimum_word()
        assert direct_loss(rows,minimum) == sum(direct_loss(b,minimum) for b in blocks) == 0
        full = model.sample_exact(rng)
        assert sum(direct_loss(b,full) for b in blocks) >= direct_loss(rows,full)
        scored += 2*sum(map(len,blocks))
    assert recognize_projective_profile(g.raw_rows(signs^1),7,t=1) is None
    bad = list(rows)
    bad[0] = (-bad[0][0],) + bad[0][1:]
    assert recognize_projective_profile(bad,7) is None
    compact = OrdinaryRankPrint(raw)
    assert compact.width == 120 and recognize_projective_profile(compact.rows,7) is None
    for _ in range(4):
        x = rng.getrandbits(g.points)
        y,_ = compact.compress(x)
        assert profile(raw,x)[0] == profile(compact.rows,y)[0]
    # Swap two original words of equal zero loss. A permutation fixing all but two
    # words in this dimension cannot be affine, by the size of an affine fixed set.
    base = g.linear[1]
    def twist(x):
        return base if x==0 else 0 if x==base else x
    unsigned = g.raw_rows()
    for x in (0,base,1,2,3):
        assert profile(unsigned,twist(x)) == profile(unsigned,x)
    assert twist(1)^twist(2)^twist(0) != twist(3)
    return len(rows),compact.width,scored


if __name__ == "__main__":
    print("literal quarter- and half-weight pure cubics",fractional_prints(),flush=True)
    print("residue squares, four-sets, even graphs and polar tests",modular_controls(),flush=True)
    print("exact scalar agreement and four-bin changes on the rank reprint",scalar_control(),flush=True)
    print("permuted profile recognition, scalar-only width, complete native rows",literal_recognition(),flush=True)
