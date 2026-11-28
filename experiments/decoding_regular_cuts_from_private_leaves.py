"""Finite controls for cloud-sign inversion from distinct private leaves."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random

from thermal_cuts_on_regular_graphs_of_growing_girth import cut, fold, literal_graph


PAIRS = ((0, 1), (0, 2), (1, 2))
INVERSE = ((-1, -1, 1), (-1, 1, -1), (1, -1, -1))


def legal_leaves(x, y):
    return [z for z in (-1, 1) if len({x, y, z}) > 1]


def mean(values):
    return Q(sum(values), len(values))


def invert(batch_means):
    return [sum(a*l for a, l in zip(row, batch_means)) for row in INVERSE]


def clip(x):
    return max(-1, min(1, x))


def triangle_controls():
    k = 3
    checks = nonconstant = readouts = mgfs = four_leaf = 0
    for flat in product((-1, 1), repeat=3*k):
        clouds = [flat[k*j:k*(j+1)] for j in range(3)]
        b = list(map(mean, clouds))
        expected = []
        matched = []
        for batch, (i, j) in enumerate(PAIRS):
            by_matching = []
            one_edge_mgfs = []
            for copy in (0, 1):
                local = []
                for h in range(k):
                    x, y = clouds[i][h], clouds[j][(batch+h+copy) % k]
                    leaves = legal_leaves(x, y)
                    local.append(mean(leaves))
                    one_edge_mgfs.append(mean([Q(2)**z for z in leaves]))
                by_matching.append(mean(local))
            # Two edge-disjoint matchings have the same projected mean.
            assert by_matching[0] == by_matching[1] == -(b[i]+b[j])/2
            matched.append(by_matching)
            expected.append(mean(by_matching))
            # Three distinct leaf measurements on one common word: conditional
            # independence after choosing edges, averaged over the sampled set.
            actual_mgf = sum(prod(group) for group in combinations(one_edge_mgfs, 3))/comb(2*k, 3)
            assert actual_mgf <= mean(one_edge_mgfs)**3
            mgfs += 1
        assert invert(expected) == b
        for i, j in PAIRS:
            # Cross-batch private leaves are distinct. Even if B=C the two
            # matching indices are different, so conditional means multiply.
            uniform_report = sum(INVERSE[i][u]*INVERSE[j][v]*matched[u][0]*matched[v][1]
                                 for u, v in product(range(3), repeat=2))/9
            assert 9*uniform_report == b[i]*b[j]
            readouts += 1
        squares = [((b[i]+b[j])/2)**2 for i,j in PAIRS]
        target = (sum(squares)-1)**2 + sum(x*(1-x) for x in squares)
        for batch_signs in product((-1,1), repeat=3):
            # Each product on two indices uses the two different matchings
            # in that batch; different batches have separate physical leaves.
            first = [batch_signs[q]*matched[q][0] for q in range(3)]
            second = [batch_signs[q]*matched[q][1] for q in range(3)]
            two = [first[q]*second[q] for q in range(3)]
            four = [first[q]*first[r]*second[q]*second[r] for q,r in PAIRS]
            assert 1-sum(two)+2*sum(four) == target
            four_leaf += 1
        nonconstant += any(len(set(cloud)) > 1 for cloud in clouds)
        checks += 1
    return checks, nonconstant, readouts, mgfs, four_leaf


def conditional_cut(means, edges):
    return sum((1-means[u]*means[v])/2 for u, v in edges)/len(edges)


def fix_word(means, edges):
    current = list(map(Q,means))
    before = conditional_cut(current, edges)
    for v in range(len(current)):
        neighbors = [b if a == v else a for a,b in edges if a == v or b == v]
        current[v] = Q(1 if sum(current[u] for u in neighbors) <= 0 else -1)
    bits = [int(x > 0) for x in current]
    assert Q(cut(bits, edges), len(edges)) >= before
    return bits


def rounding_controls():
    clauses = [(1, -2, 3), (-1, 2, 4)]
    strength = 8
    k = 13
    ports, edges = literal_graph(clauses, strength)
    triangles = []
    for c, row in enumerate(clauses):
        for flip in (0, 1):
            triangles.append([6*c+2*j+((int(lit < 0)) ^ flip) for j,lit in enumerate(row)])
    n = 6*len(clauses)
    rng = Random(3190)
    perfect = clipped = 0
    for trial in range(85):
        # Some trials lie close to a source witness, some have arbitrary
        # patterns. All private leaf signs are sampled once on the same word.
        if trial % 2 == 0:
            witness = {1:1, 2:1, 3:-1, 4:1}
            clouds = [[0]*k for _ in range(n)]
            for i,pairs in ports.items():
                for p,neg in pairs:
                    clouds[p], clouds[neg] = [witness[i]]*k, [-witness[i]]*k
            for _ in range(2):
                v, h = rng.randrange(n), rng.randrange(k)
                clouds[v][h] *= -1
        else:
            clouds = [[rng.choice((-1,1)) for _ in range(k)] for _ in range(n)]
        same_batch_and_wedge(clouds, triangles, edges, ports, clauses, strength)
        true_means = list(map(mean, clouds))
        est = [Q(0)]*n
        observed_errors = []
        for triangle in triangles:
            observed = []
            for i,j in PAIRS:
                v, w = triangle[i], triangle[j]
                # Use independent samples on four edge-disjoint cyclic
                # matchings of the complete bipartite finite batch.
                leaves = []
                for shift in range(4):
                    h = rng.randrange(k)
                    leaves.append(rng.choice(legal_leaves(clouds[v][h], clouds[w][(h+shift)%k])))
                observed.append(mean(leaves))
                observed_errors.append(abs(observed[-1]+(true_means[v]+true_means[w])/2))
            for v,x in zip(triangle, invert(observed)):
                est[v] = clip(x)
                clipped += est[v] != x
        average_error = mean([abs(a-b) for a,b in zip(est,true_means)])
        assert average_error <= 3*mean(observed_errors)
        # In these complete finite batches the empirical physical cut
        # exactly equals the independent-cloud cut at the true means.
        physical = Q(sum((k-sum(x > 0 for x in clouds[v]))*sum(y > 0 for y in clouds[w])
                         +sum(x > 0 for x in clouds[v])*(k-sum(y > 0 for y in clouds[w]))
                         for v,w in edges), len(edges)*k*k)
        assert physical == conditional_cut(true_means,edges)
        assert conditional_cut(est,edges) >= physical - average_error
        word = fix_word(est,edges)
        sync = fold(word,ports)
        recovered = {i:sync[pairs[0][0]] for i,pairs in ports.items()}
        failures = sum(len({recovered[abs(l)] ^ (l < 0) for l in row}) == 1 for row in clauses)
        assert cut(sync,edges) == (3*strength+4)*len(clauses)-4*failures
        assert cut(sync,edges) >= cut(word,edges)
        perfect += failures == 0
    assert perfect and clipped
    return perfect, clipped


def thermal_majority_control():
    # A weighted K_{2,2} consistency fiber (spectral gap from the top is 1)
    # has two external triangle incidences at every site. Enumerate every
    # outside pin, including the worst possible field on any defect.
    multiplicity = 16
    internal_degree = 2*multiplicity
    gain_per_defect = Q(internal_degree,2)-2
    polarities = (1,1,-1,-1)
    words = list(product((-1,1),repeat=4))
    checked = tails = 0
    largest = Q(0)
    for pins in product((-1,1), repeat=8):
        def cuts(x):
            internal = multiplicity*sum(x[i]!=x[j] for i in (0,1) for j in (2,3))
            return internal+sum(x[i]!=pins[2*i+t] for i in range(4) for t in range(2))
        mass = [0]*3
        for x in words:
            phase = 1 if sum(r*y for r,y in zip(polarities,x)) >= 0 else -1
            synchronized = tuple(phase*r for r in polarities)
            h = sum(y!=z for y,z in zip(x,synchronized))
            assert cuts(synchronized)-cuts(x) >= gain_per_defect*h
            mass[h] += 1 << cuts(x)
            checked += 1
        for j in (1,2):
            actual = Q(sum(mass[j:]),sum(mass))
            bound = sum(comb(4,l)*Q(2)**(-int(gain_per_defect)*l) for l in range(j,3))
            assert actual <= bound < 1
            largest = max(largest,actual)
            tails += 1
    return checked, tails, largest


def same_batch_and_wedge(clouds, triangles, edges, ports, clauses, strength):
    k = len(clouds[0])
    n = len(clouds)*k
    phase = {i:(1 if sum(sum(clouds[p])-sum(clouds[neg]) for p,neg in pairs) >= 0 else -1)
             for i,pairs in ports.items()}
    sync = [0]*len(clouds)
    for i,pairs in ports.items():
        for p,neg in pairs:
            sync[p],sync[neg] = phase[i],-phase[i]
    h = sum(y!=sync[v] for v,cloud in enumerate(clouds) for y in cloud)
    failed = sum(len({phase[abs(l)]*(1 if l>0 else -1) for l in row})==1 for row in clauses)
    vfrac = Q(failed,len(clauses))
    b = list(map(mean,clouds))
    batches = [(tri[a],tri[b]) for tri in triangles for a,b in PAIRS]
    matched = mean([((b[u]+b[v])/2)**2 for u,v in batches])
    synced_batches = mean([int(sync[u]==sync[v]) for u,v in batches])
    assert synced_batches == (1+2*vfrac)/3
    assert abs(matched-synced_batches) <= Q(4*h,n)

    degree = (strength+2)*k
    neighbors = [[] for _ in clouds]
    for i,j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    same = [{sign:sum(s==sign for s in c) for sign in (-1,1)} for c in clouds]
    wedge = 0
    synced_wedge = 0
    physical = 0
    for i,nbrs in enumerate(neighbors):
        for y in clouds[i]:
            uncut = sum(same[j][y] for j in nbrs)
            wedge += uncut*(uncut-1)
            physical += degree-uncut
        equal = k*sum(sync[i]==sync[j] for j in nbrs)
        synced_wedge += k*equal*(equal-1)
    den = n*degree*(degree-1)
    b0 = Q(2*k*(k-1),3*degree*(degree-1))
    b1 = Q(2*k*(2*k-1),degree*(degree-1))
    assert Q(synced_wedge,den) == b0+(b1-b0)*vfrac
    assert abs(Q(wedge-synced_wedge,den)) <= Q(3*h,n)
    # Complete within-variable consistency batches have second eigenvalue 0.
    sync_count = k*k*((3*strength+4)*len(clauses)-4*failed)
    assert physical % 2 == 0
    assert sync_count-physical//2 >= k*(Q(strength,2)-2)*h


def separate_word_control():
    # Mix a signed triangle equally with its global complement. Joint leaf
    # observations from its two matchings recover every rail-pair moment.
    base = (1,-1,-1)
    joint = [Q(0)]*3
    marginal = [Q(0)]*3
    for phase in (-1,1):
        b = [phase*x for x in base]
        batch = [mean(legal_leaves(b[i],b[j])) for i,j in PAIRS]
        for t in range(3):
            marginal[t] += batch[t]/2
        for t,(i,j) in enumerate(PAIRS):
            joint[t] += sum(INVERSE[i][u]*INVERSE[j][v]*batch[u]*batch[v]
                            for u,v in product(range(3),repeat=2))/2
    assert marginal == [0,0,0]
    independent_words = [invert(marginal)[i]*invert(marginal)[j] for i,j in PAIRS]
    assert independent_words == [0,0,0] and joint == [-1,-1,1]
    return tuple(joint)


def low_invariant_grid():
    grid = {Q(i,8) for i in range(-8,9)}
    for x in (Q(125,128), Q(63,64), Q(127,128), Q(255,256)):
        grid.update((x, -x))
    admitted = nonpolar = 0
    for b in product(sorted(grid),repeat=3):
        u = [((b[i]+b[j])/2)**2 for i,j in PAIRS]
        f = (sum(u)-1)**2+sum(x*(1-x) for x in u)
        assert f == 1-sum(u)+2*sum(u[i]*u[j] for i,j in PAIRS)
        if f < Q(1,64):
            high = [ij for ij,x in zip(PAIRS,u) if x > Q(1,2)]
            assert len(high) == 1 and min(map(abs,b)) > Q(1,2)
            i,j = high[0]
            k = 3-i-j
            assert b[i]*b[j] > 0 and b[i]*b[k] < 0
            admitted += 1
            nonpolar += any(abs(x) < 1 for x in b)
    assert nonpolar > 0
    return len(grid)**3, admitted, nonpolar


if __name__ == "__main__":
    patterns, nonconstant, readouts, mgfs, four = triangle_controls()
    perfect, clipped = rounding_controls()
    print(f"{patterns} exact triangle inversions ({nonconstant} nonconstant), "
          f"{readouts} signed two-leaf identities and {mgfs} distinct-sample MGF bounds")
    print(f"85 logical round-and-synchronize checks; {perfect} perfect returned words, "
          f"{clipped} clipped estimates")
    print("two independent words return zero pair means; common word:", separate_word_control())
    nodes, admitted, nonpolar = low_invariant_grid()
    print(f"{four} exact four-leaf statistics with independent batch sign flips; "
          f"{admitted}/{nodes} grid points satisfy F<1/64, including {nonpolar} nonpolar")
    comparisons, tails, largest = thermal_majority_control()
    print(f"{comparisons} pinned majority energy tests; {tails} exact conditional tail bounds; "
          f"maximum nonzero-defect probability {float(largest):.3g}")
    print("same-batch two-leaf and anonymous wedge bounds on all 85 complete-batch words")
