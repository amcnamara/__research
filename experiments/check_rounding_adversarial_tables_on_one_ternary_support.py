"""Fourier, replica, conditioning, rounding and both actual readouts on adversarial tables."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from certified_moment_bounds_for_edited_ordinary_clauses import anonymous_result, numbered_result, subset_masks
from check_recover_old_clauses_from_robust_reprints import print_rows
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from rounding_adversarial_tables_on_one_ternary_support import (
    checked_tables, clause_tables, incidence_index, ordinary_result, product_word,
    propagation_bounds, spin_given_pins, table_loss, unsigned_discrepancy, walsh_objective,
)


def sign(a,b):
    return (-1)**((a & b).bit_count())


def mean(values):
    values = tuple(values)
    return F(sum(values),len(values))


def bernoulli_loss(tables, spins):
    p = [(1-x)/2 for x in spins]
    return sum(cost*prod(p[i] if b >> j & 1 else 1-p[i] for j,i in enumerate(scope))
               for scope,entries in tables for b,cost in enumerate(entries))


def replica_and_shadow_controls():
    rng = Random(875760)
    cases = 0
    for n in (4,5,6,7):
        triples = tuple(sum(1<<i for i in e) for e in combinations(range(n),3))
        words = range(1<<n)
        for _ in range(14):
            sample = rng.sample(triples,rng.randrange(1,len(triples)+1))
            def diff(values):
                return mean(values[e] for e in sample)-mean(values[e] for e in triples)
            beta = max(diff({e:sign(e,x) for e in triples}) for x in words)
            base = rng.choices(words,k=7)
            moments = {s:mean(sign(s,x) for x in base) for s in words}
            pi = {s:prod(moments[1<<i] for i in range(n) if s >> i & 1) for s in words}
            err = {s:(moments[s]-pi[s])**2 for s in words}
            assert abs(diff(err))<=4*beta
            pairs = {e:sum(err[e^(1<<i)] for i in range(n) if e >> i & 1) for e in triples}
            assert abs(diff(pairs))<=32*beta
            for x in words:
                pair = {e:sum(sign(e^(1<<i),x) for i in range(n) if e >> i & 1) for e in triples}
                # Averaging a masked spin and its global reversal extracts the pair shadow.
                masked = {e:mean(F(sign(e,x & active)+sign(e,(x^((1<<n)-1)) & active),2)
                                 for active in range(1<<n)) for e in triples}
                assert diff(pair)==8*diff(masked) and abs(diff(pair))<=8*beta
            for e in triples:
                assert err[e] == moments[e]**2-2*moments[e]*pi[e]+pi[e]**2
            cases += 1
    return cases


def psd(matrix):
    a = [list(map(F,row)) for row in matrix]
    for k in range(len(a)):
        if a[k][k] < 0:
            return False
        if a[k][k] == 0:
            if any(a[i][k] for i in range(k+1,len(a))):
                return False
            continue
        for i in range(k+1,len(a)):
            if a[i][k]:
                scale = a[i][k]/a[k][k]
                for j in range(k+1,len(a)):
                    a[i][j] -= scale*a[k][j]
    return True


def pseudo_controls():
    # Nonintegral half-weight on seven sites: the squared sum has pseudoexpectation zero.
    n=7
    def spin(size):
        if size%2:
            return F(0)
        return prod(F(-j,n-j) for j in range(1,size,2))
    basis = subset_masks(n,3)
    mu = {s:spin(s.bit_count()) for s in subset_masks(n,6)}
    assert n+n*(n-1)*mu[3] == 0
    assert all((n-2*x.bit_count())**2>=1 for x in range(1<<n))
    for gauge in (0,13,45):
        other = {s:a*sign(gauge,s) for s,a in mu.items()}
        for functional in (other,{s:a*other[s] for s,a in mu.items()}):
            assert psd([[functional[i^j] for j in basis] for i in basis])
    for pins in combinations(range(n),2):
        for bits in range(4):
            row = spin_given_pins(mu,n,pins,bits)
            assert all(-1<=v<=1 for v in row) and sum(row)==0
    return len(basis),6,4*comb(n,2)


def adversarial_controls():
    rng = Random(68431)
    hypergraph = ((1,2,3),(1,3,4),(2,3,4))
    count = 0
    for corners in product(range(8),repeat=3):
        clauses = [tuple(-v if b >> j & 1 else v for j,v in enumerate(scope)) for scope,b in zip(hypergraph,corners)]
        ans = ordinary_result(clauses,3,pin_budget=0)
        assert ans.lower==ans.upper==0 and all(any(ans.word[abs(lit)] == (lit>0) for lit in row) for row in clauses)
        count += 1
    fractions = 0
    branches = 0
    for j in range(12):
        scopes = rng.sample(tuple(combinations(range(1,6),3)),7)
        tables = checked_tables([(e,[F(rng.randrange(9),8) for _ in range(8)]) for e in scopes])
        names,indexed,base,numerator = walsh_objective(tables)
        n = len(names)
        observed = rng.choices(range(1<<n),k=7)
        mu = {s:mean(sign(s,x) for x in observed) for s in range(1<<n)}
        actual = []
        for x in range(1<<n):
            w = tuple((x>>i)&1 for i in range(n))
            h = table_loss(indexed,w)
            assert h==base-sum(a*sign(mask,x) for mask,a in numerator.items())
            actual.append(h)
        for pins in combinations(range(n),2):
            for bits in range(4):
                spins = spin_given_pins(mu,n,pins,bits)
                compatible = [x for x in observed if all((x>>i & 1)==(bits>>j & 1) for j,i in enumerate(pins))]
                assert (spins is not None)==bool(compatible)
                if compatible:
                    assert spins==[mean(sign(x,1<<i) for x in compatible) for i in range(n)]
                    word = product_word(incidence_index(indexed,n),spins)
                    assert table_loss(indexed,word)<=bernoulli_loss(indexed,spins)
                    fractions += 1
        ans = propagation_bounds(tables,4,1,accuracy=F(1,4),step_limit=2,enumerate_small=False)
        assert ans.lower<=min(actual)<=ans.upper==table_loss(indexed,[ans.word[v] for v in names])
        branches += ans.branches
    for d in (4,5,6):
        all_scopes = list(combinations(range(d),3))
        assert unsigned_discrepancy(all_scopes,range(d),2)==(0,0)
        half = all_scopes[:len(all_scopes)//2]
        upper,lo = unsigned_discrepancy(half,range(d),2,accuracy=F(1,3),step_limit=3)
        true = max(mean(prod((-1)**(x >> i & 1) for i in e) for e in half)
                   -mean(prod((-1)**(x >> i & 1) for i in e) for e in all_scopes) for x in range(1<<d))
        assert lo <= upper and true <= upper
    return count,fractions,branches


def new_clause_controls():
    hist = [0]*8
    count = 0
    def assess(b,left):
        nonlocal count
        if b<7:
            for k in range(left+1):
                hist[b] = k
                assess(b+1,left-k)
            return
        hist[7] = left
        marg = [F(sum(hist[z] for z in range(8) if z >> i & 1),6) for i in range(3)]
        assert prod(marg)-F(hist[7],6)<=F(8,27)
        count += 1
    assess(0,6)
    assert F(2,3)**3==F(8,27)
    root_upper = F(10,1<<22)
    assert root_upper**2>F(84,1<<44)
    tau, accuracy = F(1,1<<17), F(1,1<<25)
    assert root_upper/(4*(1-tau))+F(8,27)*tau+accuracy < F(1,1<<18)
    assert root_upper/(4*(1-F(3,10)))+F(8,27)*F(3,10)+accuracy < F(3,32)
    assert root_upper/(4*(1-F(7,100)))+F(35,27)*F(7,100)+accuracy < F(3,32)
    return count


def physical_controls():
    old = [(-3,4,6)]
    lift = RobustMatchingLift(old,13)
    args = dict(solver=ordinary_result,pin_budget=0)
    basic,_,mid = numbered_result(raw_parity_rows(lift),3,**args)
    assert basic.lower==basic.upper==0 and mid is not None
    rows = []
    for a,decorated,unsigned in ((19,False,False),(25,True,True)):
        scopes = print_rows(reprinted_clauses(lift),2*lift.fibers,decorated,91,unsigned)
        result,interval,center = anonymous_result(scopes,3,**args)
        assert result.lower==result.upper==0 and center==sum(interval)/2
        rows.append(4*len(lift.base)*4*a)
    return 4*len(lift.base),rows


if __name__ == "__main__":
    print("nonclassical moment basis, PSD products, conditional marginals",pseudo_controls())
    print("all-signing words, conditioned product scores and moment branches",adversarial_controls())
    print("arbitrary new-clause joint tables",new_clause_controls())
    print("actual numbered, signed bare and unsigned decorated rows",physical_controls())
    print("full replica and pair-shadow support comparisons",replica_and_shadow_controls())
