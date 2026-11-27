"""Exact checks for completing a weak left prediction on a signed Not-2 instance."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random


def signs(n):
    return list(product((-1, 1), repeat=n))


def block_orbit(scope, target):
    return [(scope, flips) for flips in signs(3) if -prod(flips) == target]


def native(blocks, a, y):
    errors = failed = 0
    for (i, j, k), (f, g, h) in blocks:
        literal = a[i]*f, y[j]*g, y[k]*h
        errors += prod(literal) == 1
        # Unwrap the three clauses and score the actual forbidden corners.
        failed += literal in ((-1,-1,1), (-1,1,-1), (1,-1,-1))
    return Fraction(errors, len(blocks)), Fraction(failed, 3*len(blocks))


def right_matrix(blocks, a, n):
    # Entries here are scaled by 2M relative to J in the proof.
    matrix = [[0]*n for _ in range(n)]
    for (i, j, k), flips in blocks:
        assert j != k
        coefficient = -prod(flips)*a[i]
        matrix[j][k] += coefficient
        matrix[k][j] += coefficient
    return matrix


def score(matrix, u, v):
    return sum(a*b*c for a,row in zip(u,matrix) for b,c in zip(row,v))


def rounded(matrix, template, orientation):
    word = list(template)
    for i in range(len(word)):
        if word[i] == 0:
            field = sum(a*b for a,b in zip(matrix[i],word))
            word[i] = 1 if orientation*field >= 0 else -1
    return tuple(word)


def rounding_checks():
    rng = Random(20001)
    right = signs(4)
    total = 0
    for _ in range(8):
        blocks = []
        for i,j in combinations(range(4),2):
            for left in range(2):
                blocks.append(((left,i,j),rng.choice(signs(3))))
        for a in signs(2):
            matrix = right_matrix(blocks,a,4)
            optimum = max(abs(score(matrix,w,w)) for w in right)
            for u,v in product(right, repeat=2):
                bilinear = score(matrix,u,v)
                h = [(i+j)//2 for i,j in zip(u,v)]
                k = [(i-j)//2 for i,j in zip(u,v)]
                qh, qk = score(matrix,h,h), score(matrix,k,k)
                assert bilinear == qh-qk and abs(bilinear) <= 2*optimum
                value, template = max(((qh,h),(qk,k)), key=lambda item: abs(item[0]))
                orientation = 1 if value >= 0 else -1
                y = rounded(matrix,template,orientation)
                aa = tuple(orientation*i for i in a)
                error, _ = native(blocks,aa,y)
                corr = 1-2*error
                assert corr == Fraction(orientation*score(matrix,y,y),2*len(blocks))
                assert corr >= Fraction(abs(bilinear),4*len(blocks))
                total += 1
    return total


def threshold_checks():
    # One wrong parity block is nevertheless satisfied at the all-plus witness.
    scopes = [(i,j,k) for i in range(3) for j,k in combinations(range(4),2)]
    yes = [row for scope in scopes for row in block_orbit(scope,1)] + [((0,0,1),(1,1,1))]
    no = [row for scope in scopes for t in (-1,1) for row in block_orbit(scope,t)]
    alpha = Fraction(1,4*len(yes))
    comparisons = 0
    for blocks, is_yes in ((yes,True),(no,False)):
        m = len(blocks)
        if is_yes:
            assert native(blocks,(1,1,1),(1,1,1,1)) == (4*alpha,0)
        for a in signs(3):
            rho = abs(Fraction(sum(a[i] for (i,_,_),_ in blocks),m))
            matrix = right_matrix(blocks,a,4)
            vals = []
            for y in signs(4):
                e,v = native(blocks,a,y)
                corr = 1-2*e
                assert corr == Fraction(score(matrix,y,y),2*m)
                assert abs(v-e/4) <= alpha
                if corr > 16*alpha:
                    assert v < Fraction(1,8)-alpha
                vals.append(abs(corr))
            d = max(vals)
            if is_yes and rho >= 80*alpha:
                assert d >= rho-8*alpha >= 72*alpha
                assert d-alpha > 68*alpha
            if not is_yes:
                assert d <= 16*alpha and 4*d+alpha < 68*alpha
            comparisons += len(vals)
    return comparisons


def stopping_checks():
    n = 5
    candidates = signs(n)
    examined = 0
    for hidden in candidates:
        blocks = [row for i,t in enumerate(hidden) for row in block_orbit((i,0,1),t)]
        # Each sign at each position has the same empirical frequency, for any hidden word.
        for i in range(n):
            for j in range(3):
                assert sum(f[j] for (s,_,_),f in blocks if s==i)==0
        recovered = set()
        for a in candidates:
            expected = abs(Fraction(sum(g*v for g,v in zip(hidden,a)),n))
            best = 0
            for y in signs(2):
                error, loss = native(blocks,a,y)
                assert loss == error/4
                best = max(best, abs(1-2*error))
                if loss==0:
                    recovered.add(a)
                examined += 1
            assert best==expected
        assert recovered=={hidden,tuple(-g for g in hidden)}
    return examined


def folded_checks():
    n = 3
    queries = signs(n)
    half = [q for q in queries if q[0]==1]
    functions = []
    for values in signs(len(half)):
        table = dict(zip(half,values))
        table.update({tuple(-i for i in q):-v for q,v in zip(half,values)})
        singleton = [Fraction(sum(table[q]*q[i] for q in queries),len(queries)) for i in range(n)]
        assert sum(a*a for a in singleton) <= 1
        functions.append(singleton)
    checked = 0
    # Two left questions with unequal probabilities.
    for p,q in product(functions,repeat=2):
        for a,b in product(range(n),repeat=2):
            rho = abs((p[a]+2*q[b])/3)
            if rho:
                hit = Fraction(int(abs(p[a])>=rho/2)+2*int(abs(q[b])>=rho/2),3)
                assert hit >= rho/2
                for coefs in (p,q):
                    assert sum(abs(c)>=rho/2 for c in coefs) <= 4/rho**2
            checked += 1
    for left,right in product(combinations(range(n),2),repeat=2):
        for a,b in product(range(n),repeat=2):
            covered = Fraction((a in left)+2*(b in right),3)
            by_rank = [Fraction((left[i]==a)+2*(right[i]==b),3) for i in range(2)]
            assert sum(by_rank)==covered and max(by_rank)>=covered/2
    return checked


def blind_majority_checks():
    tested = 0
    for q in range(1,7):
        queries = signs(q)
        beta = Fraction(sum(abs(sum(x)) for x in queries),q*len(queries))
        if q <= 3:
            best = 0
            for values in signs(len(queries)):
                coefficients = [sum(s*x[i] for s,x in zip(values,queries)) for i in range(q)]
                best = max(best,Fraction(sum(map(abs,coefficients)),q*len(queries)))
                tested += 1
            assert best == beta
        for projected in range(q):
            agreement = corrected = 0
            for x in queries:
                for tie in range(q):
                    prediction = x[tie] if sum(x)==0 else (1 if sum(x)>0 else -1)
                    agreement += prediction*x[projected]
                    for y in (-1,1):
                        # The selected coordinate is reset with probability 1/8.
                        z = -x[projected]*y
                        corrected += 7*(-prediction*y*z) - prediction*x[projected]**2
            assert Fraction(agreement,q*len(queries)) == beta
            assert Fraction(corrected,16*q*len(queries)) == 7*beta/8
    return tested


if __name__ == "__main__":
    print(f"{rounding_checks()} bilinear completions, {threshold_checks()} signed threshold cases, "
          f"{stopping_checks()} hidden-pattern checks, {folded_checks()} folded label correlations, "
          f"{blind_majority_checks()} blind tables and six majority alphabets")
