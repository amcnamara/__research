"""Exact noncommuting word effects, local spectral projections and both native verifiers."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


BASIS = tuple(product(range(2), repeat=3))
OUTPUTS = tuple(product(range(4), repeat=3))


def positive_semidefinite(matrix):
    m = [list(row) for row in matrix]
    for i in range(len(m)):
        if m[i][i] < 0:
            return False
        if m[i][i] == 0:
            if any(m[i][j] != 0 for j in range(i+1,len(m))):
                return False
            continue
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                m[j][k] -= m[j][i]*m[i][k]/m[i][i]
    return True


def dot(left, right):
    return left[0]*right[0]+left[1]*right[1]


def effects(eigen):
    # The two signed perturbations do not commute. Their sum over four words is zero.
    z = 2*eigen[0]-1
    table = []
    for x in range(4):
        w = Q((-1)**(x>>1),4)
        u = Q((-1)**(x % 2),3)
        effect = (((1+w*(1-z))/4, u/4), (u/4, (1+w*(-1-z))/4))
        assert positive_semidefinite(effect)
        assert eigen[0]*effect[0][0]+eigen[1]*effect[1][1] == Q(1,4)
        table.append(effect)
    assert all(sum(e[i][j] for e in table) == (i==j) for i,j in product(range(2),repeat=2))
    def entry(a,b):
        return sum(table[a][0][j]*table[b][j][1] for j in range(2))
    assert entry(0,1) != entry(1,0)
    return table


def source(amplitudes):
    # All nonzero basis vectors are at distance at least two. Local reductions are diagonal.
    norm = sum(dot(a,a) for a in amplitudes.values())
    active = tuple(amplitudes)
    assert all(sum(a!=b for a,b in zip(v,w)) >= 2 for v in active for w in active if v!=w)
    eigen = [tuple(Q(sum(dot(a,a) for v,a in amplitudes.items() if v[i] == bit),norm)
                   for bit in range(2)) for i in range(3)]
    local = [effects(p) for p in eigen]
    rho = [[Q(dot(amplitudes.get(v,(0,0)), amplitudes.get(w,(0,0))),norm)
            for w in BASIS] for v in BASIS]
    # Real parts suffice for evaluating the real effects on these complex pure states.
    atoms = {}
    for x in OUTPUTS:
        atoms[x] = [[prod(local[i][x[i]][v[i]][w[i]] for i in range(3))
                     for w in BASIS] for v in BASIS]
    return eigen, rho, atoms


def expectation(matrix, rho, indices):
    return sum(rho[v][w]*matrix[w][v] for v in indices for w in indices)


def dominates(bound, matrix, indices):
    return positive_semidefinite([[bound*(v==w)-matrix[v][w] for w in indices] for v in indices])


def spectral_checks():
    fixtures = [
        {(0,0,0):(3,0),(1,1,1):(-4,0)},
        {(0,0,0):(1,0),(1,1,1):(1,0)},
        {(0,0,0):(3,0),(0,1,1):(0,1),(1,0,1):(2,1),(1,1,0):(-1,2)},
        {(0,0,0):(8,0),(0,1,1):(3,1),(1,0,1):(-2,3),(1,1,0):(1,1)},
    ]
    events = [
        {(0,0,0)}, set(OUTPUTS)-{(0,0,0)},
        {x for x in OUTPUTS if (x[0]^x[1]^x[2]) % 4 == 0},
        {x for x in OUTPUTS if x[0] == x[1] and x[2] < 2},
    ]
    totals = [0,0,0,0]
    indices = tuple(range(8))
    floors = []
    for amps in fixtures:
        eigen, rho, atoms = source(amps)
        masses = {x:expectation(m,rho,indices) for x,m in atoms.items()}
        assert min(masses.values()) >= 0 and sum(masses.values()) == 1
        for i,y in product(range(3),range(4)):
            assert sum(p for x,p in masses.items() if x[i]==y) == Q(1,4)
        point_bound = Q(1,64)/prod(min(p) for p in eigen)
        assert all(p <= point_bound for p in masses.values())
        totals[0] += len(atoms)
        for event in events:
            m = [[sum(atoms[x][v][w] for x in event) for w in indices] for v in indices]
            true = sum(masses[x] for x in event)
            assert true == expectation(m,rho,indices)
            for tau in product((Q(1,10),Q(2,5),Q(1,2),Q(4,5)), repeat=3):
                blocks = {}
                for v,bits in enumerate(BASIS):
                    bad = tuple(i for i in range(3) if eigen[i][bits[i]] < tau[i])
                    blocks.setdefault(bad,[]).append(v)
                prices = {}
                for bad, members in blocks.items():
                    good = tuple(i for i in range(3) if i not in bad)
                    projections = {tuple(x[i] for i in good) for x in event}
                    bound = Q(len(projections),4**len(good))/prod(tau[i] for i in good)
                    prices[bad] = min(1,bound)
                    assert dominates(prices[bad], m, members)
                    totals[1] += 1
                weights = (1,3,4)
                for budget in (1,3,5):
                    few = [b for b in blocks if sum(weights[i] for i in b) <= budget]
                    selected = [v for b in few for v in blocks[b]]
                    price = sum(prices[b] for b in few)
                    assert dominates(price,m,selected)
                    tail = 1-sum(rho[v][v] for v in selected)
                    lost = sum(weights[i]*eigen[i][bit] for i,bit in product(range(3),range(2))
                               if eigen[i][bit] < tau[i])
                    assert tail <= lost/budget
                    good_mass = expectation(m,rho,selected)
                    assert good_mass <= price*(1-tail)
                    # Squared triangle inequality, tested rationally even on the cross terms.
                    extra = true-good_mass-tail
                    assert extra <= 0 or extra**2 <= 4*good_mass*tail
                    totals[2] += 1
                totals[3] += 1
        floors.append((min(masses.values()),max(masses.values())))
    return totals, floors


def native_pass():
    rows = [(1 if j<15 else -1, 2+2*j,3+2*j) for j in range(30)]
    eigen, rho, atoms = source({(0,0,0):(3,0),(1,1,1):(-4,0)})
    rng = Random(418)
    results = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        printed,_ = transformed([r for block in blocks for r in block],rng)
        recovered, style, mapping = recover_printed_junctions(printed)
        model = ExteriorComponents(recovered)
        pos = sorted(row for row in model.rows if row[0]>0)
        neg = sorted(row for row in model.rows if row[0]<0)
        free = pos[:2]+neg[:1]
        critical = {pos[2],neg[1],neg[2]}
        passed = set()
        for x in OUTPUTS:
            exterior = {}
            for row in model.rows:
                _,a,b = row
                word = x[free.index(row)] if row in free else int(row not in critical)
                exterior[abs(a)] = (word & 1)^int(a<0)
                exterior[abs(b)] = (word >> 1)^int(b<0)
            raw = optimal_word(model.rows, exterior)
            score = literal_score(recovered,raw)
            actual = _physical_word(printed,recovered,style,mapping,raw,score)
            assert literal_score(printed,actual) == score == min(1+(x[0]==0)+(x[1]==0),2+(x[2]==0))
            if 32*score < 3*len(rows):
                passed.add(x)
        assert passed == set(OUTPUTS)-{(0,0,0)}
        true = sum(expectation(atoms[x],rho,range(8)) for x in passed)
        pinched = sum(rho[v][v]*atoms[x][v][v] for x in passed for v in range(8))
        assert true-pinched == Q(1,1800)
        results.append((64*len(printed),true,pinched))
    return results


if __name__ == "__main__":
    print("atoms, diagonal block prices, coherent tail tests, threshold profiles and atom ranges",
          spectral_checks(), flush=True)
    print("literal rows, coherent pass and spectral-dephased pass", native_pass(), flush=True)
