"""Four marginal selectors on the canonical square and posterior reuse on native OR."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import log, prod

from contextual_block_optimum import dot, ray
from contextual_plane_relaxation import square_contexts, trace


GROUPS = ((0, 4, 12, 16), (1, 5, 13, 17), (2, 8, 14, 20),
          (3, 9, 15, 21), (6, 10, 18, 22), (7, 11, 19, 23))
PAIRS = tuple(combinations(range(3), 2))


def determinant(rows):
    size = len(rows)
    total = 0
    for p in permutations(range(size)):
        inversions = sum(p[i] > p[j] for i,j in combinations(range(size),2))
        total += (-1)**inversions * prod(row[j] for row,j in zip(rows,p))
    return total


def square_checks():
    bases = [tuple(ray(p) for p in family if trace(p))
             for _, _, _, family in square_contexts()]
    queries = [tuple(x for x in basis if x != omitted) for basis in bases for omitted in basis]
    assert sorted(i for group in GROUPS for i in group) == list(range(24))
    answers = Counter()
    for group in GROUPS:
        for chosen in product(*(queries[i] for i in group)):
            sq_det = Q(determinant(chosen)**2,prod(dot(x,x) for x in chosen))
            assert sq_det in (Q(1,16),Q(9,16))
            answers[sq_det] += 1
    # An EPR twin measuring the same real basis can always choose an orthogonal ray.
    for basis in bases:
        for outcome, omitted in product(basis,repeat=2):
            assert any(x != omitted and dot(x,outcome) == 0 for x in basis)
    return answers


def three_selector_checks():
    bases = [tuple(ray(p) for p in family if trace(p))
             for _, _, _, family in square_contexts()]
    def projector(w):
        return tuple(tuple(Q(x*y,dot(w,w)) for y in w) for x in w)
    def lin(*terms):
        return tuple(tuple(sum(a*h[i][j] for a,h in terms) for j in range(4)) for i in range(4))
    def psd(h):
        return all(determinant([[h[i][j] for j in inds] for i in inds]) >= 0
                   for k in range(1,5) for inds in combinations(range(4),k))
    identity = tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    count = 0
    for r, s in product(bases[1],bases[0]):
        axis = next(i for i,x in enumerate(r) if x)
        ortho = tuple(x if i!=axis else 0 for i,x in enumerate(s))
        v = lin((1,projector(r)),(1,projector(ortho)))
        u = lin((1,identity),(-1,v))
        assert psd(lin((2,projector(r)),(2,projector(s)),(-1,v)))
        directions = []
        for i in range(4):
            if i == axis:
                continue
            wi = tuple(row[i] for row in u)
            assert dot(wi,wi) == Q(2,3)
            pwi = projector(wi)
            directions.append(pwi)
            answers = []
            for base in bases[3:]:
                eligible = []
                for x in base:
                    px = tuple(dot(row,x) for row in u)
                    if any(px) and projector(px) == pwi:
                        eligible.append(x)
                if len(eligible) == 3:
                    answers.append(eligible)
            assert len(answers) == 1
            for x in answers[0]:
                assert psd(lin((1,projector(x)),(-Q(1,6),pwi),(Q(2,3),v)))
                count += 1
        assert lin(*[(1,p) for p in directions]) == lin((Q(3,2),u))
    return count


CLAUSES = (((0,0),(1,0),(2,0)), ((0,1),(2,0),(3,0)),
           ((1,1),(3,1),(4,0)), ((1,0),(2,1),(4,1)))


def event(word,clause,y):
    i,j = PAIRS[y]
    return all(word[site] == forbidden for site,forbidden in (clause[i],clause[j]))


def outputs(word,clause):
    allowed = tuple(i for i in range(3) if not event(word,clause,i))
    return tuple(Q(i in allowed,len(allowed)) for i in range(3))


def entropy(weights):
    return -sum(float(p)*log(float(p)) for p in weights if p)


def history_checks():
    words = [word for word in product(range(2),repeat=5)
             if all(any(word[i] != s for i,s in clause) for clause in CLAUSES)]
    laws = [[outputs(w,c) for w in words] for c in CLAUSES]
    flags = [[[event(w,c,y) for y in range(3)] for w in words] for c in CLAUSES]

    def children(weights,query):
        for y in range(3):
            mass = [p*m[y] for p,m in zip(weights,laws[query])]
            z = sum(mass)
            if z:
                yield z,tuple(p/z for p in mass),y

    def independent_cost(weights):
        total = 0
        for c in range(len(CLAUSES)):
            for prob, _, y in children(weights,c):
                total += prob*sum(p*e[y] for p,e in zip(weights,flags[c]))
        return total/len(CLAUSES)

    prior = (Q(1,len(words)),)*len(words)
    target = .035
    assert float(independent_cost(prior)) > target
    gamma = -log(1-target)
    a = gamma/(4*log(3))
    prefix = Q(1)
    moment = prior
    steps = 0
    for steps in range(50):
        before = independent_cost(moment)
        if before <= target:
            break
        old = entropy(moment) + a*log(1/float(prefix))
        drop, best = 0, None
        for c in range(len(CLAUSES)):
            for prob, child, _ in children(moment,c):
                drop += float(prob)*(entropy(moment)-entropy(child))/len(CLAUSES)
                candidate = (entropy(child)+a*log(1/float(prefix*prob)),prefix*prob,child)
                if best is None or candidate[0] < best[0]:
                    best = candidate
        assert drop + 1e-12 >= -log(1-float(before))
        new, prefix, moment = best
        assert new <= old-3*gamma/4+1e-12
    assert independent_cost(moment) <= target
    # Test the global binary information bound for two observations, averaging
    # over every first query and answer. The hidden diagonal state has D=0.
    total_b = independent_cost(prior)
    final_h = 0
    for c in range(len(CLAUSES)):
        for pc, child, _ in children(prior,c):
            total_b += pc*independent_cost(child)/len(CLAUSES)
            for c2 in range(len(CLAUSES)):
                for pd, granddaughter, _ in children(child,c2):
                    final_h += float(pc*pd)*entropy(granddaughter)/len(CLAUSES)**2
    total_b /= 2
    assert -log(1-float(total_b)) <= (entropy(prior)-final_h)/2+1e-12
    # For a fixed query sequence the prefix replay bound counts *answer* strings.
    for c,c2 in product(range(len(CLAUSES)),repeat=2):
        dist = [pc*pd for pc,child,_ in children(prior,c) for pd,_,_ in children(child,c2)]
        assert sum(dist) == 1
        for alpha in (Q(1,5),Q(1,2),Q(3,4)):
            assert sum(z for z in dist if z < alpha/9) <= alpha
    return len(words),steps,independent_cost(prior),independent_cost(moment)


if __name__ == '__main__':
    print('Canonical squared determinants:',square_checks())
    print('Three-selector conditional operator bounds:',three_selector_checks())
    print('Satisfying support, chosen queries, initial and final independent costs:',history_checks())
