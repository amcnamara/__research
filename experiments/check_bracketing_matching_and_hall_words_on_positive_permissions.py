"""Independently price the free inactive fields and check the one-unknown-coordinate circuit."""

from itertools import combinations
from random import Random

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_shared_negations_on_matching_products import pack
from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, proof_for_color_plan
from naming_hall_cliques_on_positive_cross_permissions import native_wires
from one_uninverted_permission_for_joint_matching_certificates import optional_joint_words
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def bitset(items):
    return sum(1 << i for i in items)


def present_cross(u, v, n, y):
    return v < 2*n and (u//n == v//n or bool(y >> (n*u + v-n) & 1))


def catalogue(n):
    """Enumerate the two original objects by vertex and edge subsets, including both isolated sites."""
    full = (1 << (n*n)) - 1
    matchings = [bitset(edges) for edges in combinations(range(n*n), n)
                 if len({e//n for e in edges}) == len({e%n for e in edges}) == n]
    rectangles = {}
    for sites in combinations(range(2*n+2), n+1):
        pairs = tuple(combinations(sites, 2))
        if not all(present_cross(a, b, n, full) for a, b in pairs):
            continue
        requirements = bitset(n*a+b-n for a, b in pairs if a < n <= b)
        assert requirements
        rectangles[bitset(sites)] = requirements
    menus = []
    for y in range(full+1):
        missing = tuple(m for m in matchings if not m & y)
        cliques = tuple(h for h, r in rectangles.items() if not r & ~y)
        assert bool(missing) != bool(cliques)
        menus.append((bool(cliques), cliques or missing))
    return menus, rectangles


def top_coefficient(menus, low, high):
    free = high ^ low
    result = 0
    subset = free
    while True:
        if menus[low | subset][0]:
            result += -1 if (free ^ subset).bit_count() % 2 else 1
        if not subset:
            return result
        subset = (subset-1) & free


def read(wires, values, pos):
    return sum((values[w] >> pos & 1) << i for i, w in enumerate(wires))


def append_word(n, active, tag, inactive_matching, inactive_hall, falling=False):
    m = n*n
    return ((inactive_matching if tag else active)
            | ((active if tag else inactive_hall) << m)
            | (int(tag != falling) << (m+2*n)))


def bracket(n, menus, rectangles, reports, active):
    """Use a nonzero restricted coefficient to retain every remaining query on one actual branch."""
    lo, hi = 0, (1 << (n*n))-1
    lower, upper = [lo], [hi]
    assert top_coefficient(menus, lo, hi) == 1
    while (hi ^ lo).bit_count() > 1:
        conflict = active[lo] & rectangles[active[hi]]
        assert conflict and not conflict & ~(hi ^ lo)
        e = conflict & -conflict
        yes = top_coefficient(menus, lo | e, hi)
        no = top_coefficient(menus, lo, hi ^ e)
        assert yes != no
        if yes:
            lo |= e
            assert not menus[lo][0] and active[lo] != active[lower[-1]]
            lower.append(lo)
        else:
            hi ^= e
            assert menus[hi][0] and active[hi] != active[upper[-1]]
            upper.append(hi)
    chain = lower + upper[::-1]
    assert len(chain) == n*n+1
    assert all((b^a).bit_count() == 1 and not a & ~b for a,b in zip(chain,chain[1:]))
    return sum(bool(reports[a] & ~reports[b]) for a,b in zip(chain,chain[1:])), chain


def test_named(n, menus, rectangles, unknown, seed):
    program = optional_joint_words(n, unknown)
    c = program.circuit
    assert c.ops.count(2) == len(c.inversions) == (n*n-1).bit_length()
    active, reports, pairs = [], [], []
    all_m = (1 << (n*n))-1
    all_h = (1 << (2*n))-1
    for start in range(0,len(menus),512):
        batch = range(start,min(start+512,len(menus)))
        v = c.evaluate(pack(batch,n*n), (1 << len(batch))-1)
        for pos,y in enumerate(batch):
            tag = bool(v[program.tag] >> pos & 1)
            m = read(program.matching,v,pos)
            a = read([w[0] for w in program.vertices],v,pos)
            b = read([w[1] for w in program.vertices],v,pos)
            actual = a if tag else m
            assert tag == menus[y][0] and actual in menus[y][1]
            if tag:
                assert m == all_m and a ^ b == all_h
            else:
                assert a == b == 0
            active.append(actual)
            reports.append(append_word(n, actual, tag, m, a))
            pairs.append(b)
    for low in range(len(menus)):
        if low >> unknown & 1:
            continue
        high = low | 1 << unknown
        assert not reports[low] & ~reports[high] and not pairs[low] & ~pairs[high]
        if menus[low][0] == menus[high][0]:
            assert reports[low] == reports[high] and pairs[low] == pairs[high]
    charged, chain = bracket(n,menus,rectangles,reports,active)
    assert charged == n*n-1
    for falling in (False,True):
        fixed = [append_word(n, v, menus[y][0], 0, 0, falling) for y,v in enumerate(active)]
        assert sum(bool(fixed[a]&~fixed[b]) for a,b in zip(chain,chain[1:])) == n*n
    # Arbitrary unrelated selections and input-dependent inactive values on both signs.
    rng = Random(seed)
    independent = [rng.choice(ws) for _,ws in menus]
    arbitrary = [append_word(n, independent[y], tag, rng.getrandbits(n*n), rng.getrandbits(2*n))
                 for y,(tag,_) in enumerate(menus)]
    hostile, _ = bracket(n,menus,rectangles,arbitrary,independent)
    assert hostile >= n*n-1
    return len(menus), len(c.ops), len(c.inversions), charged, hostile


def all_crossings(n):
    menus, rect = catalogue(n)
    tested = eligible = 0
    for hi,(tag,hs) in enumerate(menus):
        if not tag:
            continue
        lo = hi
        while True:
            if not menus[lo][0]:
                for m in menus[lo][1]:
                    for h in hs:
                        cross = m & rect[h]
                        assert cross and not cross & ~(hi ^ lo)
                        if (hi ^ lo).bit_count() == 1:
                            # The two extremal inactive blocks permit the very same outputs
                            # on the raw sides except for the required rising bits.
                            before = append_word(n,m,False,0,0)
                            after = append_word(n,h,True,(1 << (n*n))-1,0)
                            assert not before & ~after
                            assert before & ~append_word(n,h,True,0,0)
                            eligible += 1
                        tested += 1
            if not lo:
                break
            lo = (lo-1) & hi
    return tested, eligible


def native():
    n, e = 3, 4
    program = optional_joint_words(n, e)
    c = program.circuit
    host = public_host(8)
    original_count = len(c.ops)
    wires = native_wires(program, host)
    # P6 missing path on the first six vertices. Its unique missing matching is the diagonal.
    missing_path = bitset((0,3,4,7,8))
    low = 511 ^ missing_path
    high = low | (1 << e)
    values = c.evaluate(pack((low,high),9),3)
    assert values[program.tag] == 2 and len(c.inversions) == 4
    m = read(program.matching,values,0)
    assert m == bitset((0,4,8)) and read(program.matching,values,1) == 511
    h = read([x[0] for x in program.vertices],values,1)
    def graph(y):
        return tuple(int(present_cross(i,j,n,y)) for i,j in combinations(range(8),2))
    low_graph, high_graph = graph(low), graph(high)
    rows = list(host.printed_permissions(high_graph))
    physical = bytearray(values[w] >> 1 & 1 for w in wires)
    selected = {i+1 for i in range(6) if h >> i & 1}
    assert physical == host.lift(selected) + bytes(3 * len(high_graph))
    def failures(block):
        return sum(not any(physical[abs(l)] == (l > 0) for l in row) for row in block)
    assert failures(host.clauses) == failures(rows) == 0
    # The same full assignment on the one-edge negative must fail a printed permission.
    negative_rows = list(host.printed_permissions(low_graph))
    lost = failures(negative_rows)
    assert lost > 0
    # Negative certification consumes the reported matching and the raw file. Supply a
    # proper coloring from its edges and review the complete original resolution derivation.
    colors = tuple(range(n)) + tuple(next(i for i in range(n) if m >> (n*i+j) & 1)
                                     for j in range(n)) + (0,0)
    assert all(colors[i]!=colors[j] for (i,j),present in zip(combinations(range(8),2),low_graph)
               if present)
    data = NumberedCliqueInput([*host.clauses,*negative_rows])
    assert tuple(data.graph) == low_graph
    arm = proof_for_color_plan(data,(ColorArm(0,colors,frozenset()),))
    assert not arm.proof.steps[arm.root].clause
    stats = check_native_proof(data,arm.proof,(arm.root,),arm.definitions,arm.truth,lambda v:v)
    assert stats[0] == len(arm.proof.steps)
    return (original_count,len(c.ops),len(c.inversions),low,high,m,h,len(physical)-1,
            len(host.clauses)+len(rows),lost,stats)


def growing_circuits():
    rows = []
    for n in (8,12):
        size = n*n
        full = (1 << size)-1
        e = size-1
        p = optional_joint_words(n,e)
        c = p.circuit
        diag = bitset(i*n+i for i in range(n))
        row = (1 << n)-1
        rng = Random(9612+n)
        trial = [0,full,full^diag,full^(diag^(1 << e)),row,row^1]
        trial.extend(rng.getrandbits(size) for _ in range(90))
        values = c.evaluate(pack(trial,size),(1 << len(trial))-1)
        hall_count = 0
        for pos,y in enumerate(trial):
            if values[p.tag] >> pos & 1:
                hall_count += 1
                h = read([a for a,_ in p.vertices],values,pos)
                sites = [i for i in range(2*n) if h >> i & 1]
                assert len(sites)==n+1 and all(present_cross(i,j,n,y) for i,j in combinations(sites,2))
                assert read(p.matching,values,pos)==full
            else:
                word = read(p.matching,values,pos)
                edges = [e for e in range(size) if word >> e & 1]
                assert not word & y and len(edges)==n
                assert {e//n for e in edges} == {e%n for e in edges} == set(range(n))
        assert 0 < hall_count < len(trial) and c.ops.count(2) == (size-1).bit_length()
        rows.append((n,len(trial),hall_count,len(c.ops),c.ops.count(2)))
    return rows


def trials():
    for n in (1,2,3,4):
        menus, rect = catalogue(n)
        sites = range(n*n) if n<=3 else (0,15)
        runs = [test_named(n,menus,rect,e,8911+e) for e in sites]
        print("side, unchecked coordinate count, last cube/gates/NOT/decreases/hostile",
              n,len(runs),runs[-1],flush=True)
    print("side-three ordered active pairs and adjacent crossings",all_crossings(3),flush=True)
    print("growing side, trials, Hall words, gates, NOT",growing_circuits(),flush=True)
    print("native gates before/after, NOT, low/high, matching/clique, bits, clauses, loss, proof",
          native(),flush=True)


if __name__ == "__main__":
    trials()
