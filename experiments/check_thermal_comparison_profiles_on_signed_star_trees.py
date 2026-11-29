"""Exact finite controls for signed tree probabilities, original native conditionals and informed edits."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod
from random import Random

from boundary_spin_word import determinant
from check_sat_loss_at_five_row_junctions import clause_weight, print_native
from readout_frontier import basis_insert
from winding_at_signed_five_row_junctions import complete_source_word, exact_choice


def native_energy():
    occurrences = Counter()
    for signs in product((1,-1), repeat=3):
        clause = tuple((i+1)*s for i,s in enumerate(signs))
        for decorated in (False,True):
            _, _, blocks = print_native([clause], decorated)
            for old in (1,2,3):
                rows = [r for r in blocks[0] if any(abs(v) == old for v in r)]
                neighbors = sorted({abs(v) for r in rows for v in r}-{old})
                for assignment in product((0,1), repeat=len(neighbors)):
                    values = dict(zip(neighbors, assignment))
                    def failures(bit):
                        values[old] = bit
                        return sum(not any(values[abs(v)] == (v>0) for v in r) for r in rows)
                    change = abs(failures(0)-failures(1))
                    occurrences[change] += 1
                    assert change <= 2
    assert occurrences[2] > 0
    return tuple(sorted(occurrences.items()))


def thermal_exterior():
    # Two named pivot variables and four exterior variables. Sum every private completion
    # with the literal one-clause partition identity, and both pivot values on each side.
    rows = [(5,1,-2), (-5,2,3), (5,-3,4), (-5,-4,1),
            (6,-1,-3), (-6,3,2), (6,-2,4), (-6,4,-1)]
    D = max(sum(any(abs(v) == i for v in row) for row in rows) for i in range(1,5))
    source = []
    passed = pinned = signed_rows = 0
    native_results = []
    for decorated in (False,True):
        _, _, blocks = print_native(rows, decorated)
        stride = 7 if decorated else 5
        received = [tuple(b[stride*j][2] for j in range(3)) for b in blocks]
        assert received == rows
        signed_rows += sum(map(len, blocks))
        for t in (F(1,2),F(1,8),F(1,2**256)):
            local = {truth: clause_weight(truth,t,decorated) for truth in product((0,1),repeat=3)}
            scale = lcm(*(v.denominator for v in local.values()))
            integer = {k:int(v*scale) for k,v in local.items()}
            weights = Counter()
            all_sources = {}
            for word in range(64):
                def truth(row):
                    return tuple(((word >> (abs(v)-1)) & 1) ^ (v<0) for v in row)
                all_sources[word] = prod(integer[truth(c)] for c in received)
                weights[word % 16] += all_sources[word]
            total = weights.total()
            mu = 1/(1+t**(2*D))
            cap = [(mu.numerator**k,mu.denominator**k) for k in range(5)]
            for pin, bit in [(0,0),(1,0),(1,1),(8,0),(8,1)]:
                allowed = {w:v for w,v in weights.items() if int(bool(w & pin)) == bit}
                denom = sum(allowed.values())
                for cnt in (1,2,3):
                    for forms in combinations(range(1,16),cnt):
                        basis = {}
                        for mask in forms:
                            basis_insert(basis, mask & ~pin)
                        left, right = cap[len(basis)]
                        buckets = Counter()
                        for w, weight in allowed.items():
                            tag = tuple((w & mask).bit_count() % 2 for mask in forms)
                            buckets[tag] += weight
                        assert max(buckets.values())*right <= denom*left
                        if pin:
                            pinned += 1
                        else:
                            passed += 1
            source.append({w:F(v,total) for w,v in weights.items()})
            if t == F(1,2**256):
                # Lift a nonuniform four-bit law with the exact pivot and private conditionals.
                beta = {w:F(1+int(((w//4-w%4) % 4) in (2,3)),24) for w in range(16)}
                assert sum(beta.values()) == 1
                C = sum(F(v,total)**2/beta[w] for w,v in weights.items())
                full_sum = sum(F(v,total)**2/(beta[z%16]*F(v,weights[z%16])) for z,v in all_sources.items())
                assert full_sum == C and C >= 1
                rng = Random(8063+decorated)
                observed = []
                for _ in range(4):
                    x = exact_choice(tuple(beta),tuple(beta.values()),rng)
                    choices = tuple(i for i in all_sources if i % 16 == x)
                    z = exact_choice(choices,[F(all_sources[i]) for i in choices],rng)
                    word = complete_source_word(received,decorated,t,{i+1:(z>>i)&1 for i in range(6)},rng)
                    assert len(word) == max(abs(v) for block in blocks for c in block for v in c)
                    loss = sum(not any(word[abs(v)] == (v>0) for v in c) for block in blocks for c in block)
                    physical_Z = F((1 << (1+len(rows)))*total,scale**len(rows))
                    pinned_Z = F((1 << (1+len(rows)))*weights[x],scale**len(rows))
                    assert (t**loss/physical_Z)/(beta[x]*t**loss/pinned_Z) == F(weights[x],total)/beta[x]
                    observed.append(loss)
                native_results.append((len(word),observed))
    return source,(D, signed_rows, passed, pinned, native_results)


def max_volume(rows):
    """Build a locally maximal volume basis of distinct normalized conditional rows."""
    rows = sorted(set(rows))
    size = len(rows[0])
    def minor(basis, cols):
        return determinant([[r[j] for j in cols] for r in basis])
    basis, cols = [], []
    for r in rows:
        col = next((j for j in range(size) if j not in cols and minor(basis+[r],cols+[j])),None)
        if col is not None:
            cols.append(col)
            basis.append(r)
    volume = abs(minor(basis,cols))
    while True:
        candidate = next(((j,r) for j in range(len(basis)) for r in rows
                          if abs(minor(basis[:j]+[r]+basis[j+1:],cols)) > volume),None)
        if candidate is None:
            break
        j,r = candidate
        basis[j] = r
        volume = abs(minor(basis,cols))
    d = len(basis)
    avg = tuple(sum(r[j] for r in basis)/d for j in range(size))
    assert sum(avg) == 1
    for r in rows:
        assert all(v <= d*a for v,a in zip(r,avg))
    return d,avg


def dominator(law,n):
    flat = list(law)
    marg, ranks = [], []
    for i in range(n):
        joint = defaultdict(lambda:[F(0) for _ in range(4)])
        for z in flat:
            joint[z[:i]][z[i]] += law[z]
        rows = [tuple(v/sum(r) for v in r) for r in joint.values() if sum(r)]
        d,q = max_volume(rows)
        marg.append(q)
        ranks.append(d)
    for z,v in law.items():
        assert v <= prod(ranks)*prod(q[x] for q,x in zip(marg,z))
    return ranks,marg


def signed_laws(n):
    # A square slack matrix has signed rank three. Its support needs four rectangles.
    slack = ((0,0,1,1),(1,0,0,1),(1,1,0,0),(0,1,1,0))
    coords = ((1,0,0),(0,1,0),(0,0,1),(1,-1,1))
    support = {(x,y) for x,y in product(range(4),repeat=2) if slack[x][y]}
    rectangles = []
    for xmask,ymask in product(range(1,16),repeat=2):
        rect = {(x,y) for x,y in product(range(4),repeat=2) if xmask>>x&1 and ymask>>y&1}
        if rect <= support:
            rectangles.append(rect)
    assert all(set.union(*menu) != support for menu in combinations(rectangles,3))
    states = list(product(range(4),repeat=n))
    laws = []
    for floor in (0,1):
        v = [[cell+floor for cell in row] for row in slack[:3]]
        q = {}
        for z in states:
            edges = [sum(coords[x][b]*v[b][y] for b in range(3)) for x,y in zip(z,z[1:])]
            assert edges == [slack[x][y]+floor for x,y in zip(z,z[1:])]
            q[z] = prod(edges)
        Z = sum(q.values())
        laws.append({z:F(w,Z) for z,w in q.items()})
    matrices = (((1,1),(0,1)),((1,-1),(1,0)),((0,1),(-1,1)),((1,0),(1,-1)))
    q = {}
    for z in states:
        l,r = 1,1
        for x in z:
            a,b = matrices[x]
            l,r = l*a[0]+r*b[0], l*a[1]+r*b[1]
        q[z] = (l-r)**2
    Z = sum(q.values())
    laws.append({z:F(w,Z) for z,w in q.items()})
    assert any(v == 0 for v in laws[-1].values())
    return laws,len(rectangles)


def mask_word(w):
    a,b = w%4,w//4
    return (a,b,a^b,a)


def adjusted(q,alphabet,n,radius,eligible):
    # A tie is resolved in favor of the first eligible target, using the whole input and output.
    delta = F(radius,n)
    assert 0 < delta <= 1-F(1,alphabet)
    cost = 1/((1-delta)**(n-radius)*(delta/(alphabet-1))**radius)
    smoothed = q
    for i in range(n):
        after = {}
        for y in q:
            other = sum(smoothed[y[:i]+(s,)+y[i+1:]] for s in range(alphabet) if s != y[i])
            after[y] = (1-delta)*smoothed[y]+delta/(alphabet-1)*other
        smoothed = after
    fixed = Counter()
    actual_hits = 0
    for z,v in q.items():
        y = next((w for w in eligible if sum(a!=b for a,b in zip(z,w)) <= radius), z)
        fixed[y] += v
        actual_hits += y in eligible
    assert sum(smoothed.values()) == fixed.total() == 1
    for y in q:
        assert fixed[y] <= cost*smoothed[y]
    return smoothed,fixed,cost,actual_hits


def charts(source):
    laws,rectangles = signed_laws(4)
    words = [mask_word(x) for x in range(16)]
    results, tests, repaired, event_tests = [],0,0,0
    for q in laws:
        ranks,_ = dominator(q,4)
        assert all(d <= 4 for d in ranks)
        results.append(ranks)
        for radius in (1,2):
            sample_q,after,cost,_ = adjusted(q,4,4,radius,words)
            ds,proxies = dominator(sample_q,4)
            repaired += len(q)
            for target in source:
                true = {mask_word(x):v for x,v in target.items()}
                maxp = [max(sum(p for z,p in true.items() if z[i] == y) for y in range(4))
                        for i in (2,3)]
                ceiling = prod(maxp)*prod(ds)*cost
                C = None if any(after[z] == 0 for z in true) else sum(p*p/after[z] for z,p in true.items())
                assert C is None or C*ceiling >= 1
                tests += 1
                for T in (F(1),F(9,8),F(3,2),F(2)):
                    good = [z for z in true if all(proxies[i][z[i]] <= T*m for i,m in zip((2,3),maxp))]
                    assert sum(true[z] for z in good) >= 1-2/T
                    assert sum(after[z] for z in good) <= ceiling*T*T
                    event_tests += 1
    assert max(results[-1]) > 2
    return rectangles,results,repaired,tests,event_tests


def exact_menu():
    tested,atoms = 0,0
    for d in range(1,6):
        for copies in range(2,5):
            for shared in range(d+1):
                R = 1 << shared
                # Each chart fixes the same shared prefix at all pieces. Its untouched positions
                # are drawn independently within each piece and across pieces.
                alphabet = 1 << d
                target_mass = F(1,alphabet)
                equal_atom = F(1,R*(1 << (d-shared))**copies)
                C = alphabet*target_mass**2/equal_atom
                assert C == 2**((copies-1)*(d-shared))
                assert C*R**(copies-1) == alphabet**(copies-1)
                if alphabet**copies <= 4096:
                    q = {z:equal_atom if len({a>>(d-shared) for a in z}) == 1 else F(0)
                         for z in product(range(alphabet),repeat=copies)}
                    assert sum(q.values()) == 1
                    assert sum(target_mass**2/q[(x,)*copies] for x in range(alphabet)) == C
                    atoms += len(q)
                tested += 1
    # Forcing a radius-sized change to one particular word attains the pointwise noise cost.
    for n in range(2,7):
        h = n//2
        d = F(h,n)
        cost = 1/((1-d)**(n-h)*(d/3)**h)
        assert cost*((1-d)**(n-h)*(d/3)**h) == 1
    return tested,atoms


if __name__ == "__main__":
    print("Native one-occurrence flip sizes and counts", native_energy())
    source,summary = thermal_exterior()
    print("Exterior degree, native rows, affine caps and pinned caps", summary)
    print("Slack rectangles, conditional ranks, repaired atoms, moments and events", charts(source))
    print("Attaining posterior menus and enumerated probability atoms", exact_menu())
