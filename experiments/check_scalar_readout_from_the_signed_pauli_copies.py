"""Exercise old-name extraction, native scores under coherent complement, and finite lift prices."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from random import Random

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    COST_TILT as z, COUNT_TILT as u, DEGREE, PRE_JOIN_FRACTION,
    fair_loss_mass, joint_terms, log_bounds,
)
from public_pauli_labels_on_folded_sat_stars import IndexedPauliLift
from scalar_readout_from_the_signed_pauli_copies import (
    absolute_score, decode_folded_readout, round_old_names,
)


def genuine_scalar_reads():
    rng = Random(71023)
    groups = defaultdict(list)
    for missing,pivot,side,x,y,phase,mass in actual_atoms():
        if missing in (1,3) and pivot == 1:
            groups[missing,side].append((x,y,phase,mass))
    banks = []
    for group in groups.values():
        rows = rng.sample(group,40)
        total = sum(row[-1] for row in rows)
        banks.append([(x,y,(-1)**phase*F(w,len(groups)*total)) for x,y,phase,w in rows])
    names = {site for bank in banks for x,y,_ in bank for site in (x,y)}
    width = 2
    axes = range(4**width)
    honest = {v:(-1)**((v-1)&1) for v in names}
    tested = []
    for kind in ("honest", "odd", "varying", "shared sign"):
        even = {}
        for axis in axes:
            if kind == "honest":
                even[axis] = honest
            elif kind == "odd":
                even[axis] = dict.fromkeys(names,0)
            elif kind == "shared sign":
                even[axis] = {v:honest[v]*(-1)**axis for v in names}
            else:
                even[axis] = {v:F(rng.randrange(-3,4),3) for v in names}
        res,word = decode_folded_readout(banks,even,width)
        attained = absolute_score(banks,word)
        assert set(word) == names and all(abs(bit)==1 for bit in word.values())
        assert attained >= res/2
        if kind == "honest":
            assert res == absolute_score(banks,honest) and res >= F(1,2)
        if kind == "odd":
            assert res == 0
        tested.append((kind,round(float(res),6),round(float(attained),6)))
    # On signed proper pairs, rounding a biased old table works independently of Pauli labels.
    comparisons = 0
    for _ in range(48):
        f = {site:F(rng.randrange(-9,10),9) for site in names}
        assert absolute_score(banks,round_old_names(banks,f)) >= absolute_score(banks,f)
        comparisons += 1
    try:
        round_old_names([[(1,1,F(1))]],{1:F(1,2)})
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a diagonal term")
    return sum(map(len,banks)),comparisons,tested


def verifier_influences():
    # Remove one of the thirty pairs. A conditional resampling changes only this pair.
    cost = [z**i for i in range(16)]
    count = {i:u**(i-30) for i in range(61)}
    slope = u**28*max((u-1)**2,abs((u-1)**2-u*u*(1-z)))/4
    checks = 0
    for i,j in product(range(15),range(16)):
        loss = min(i,j)
        with_critical = min(i+1,j)
        for mixed in range(30-i-j):
            k = 2*(i+j)+mixed
            direct = (cost[loss]*count[k]+cost[with_critical]*count[k+2]-2*cost[loss]*count[k+1])/4
            expanded = cost[loss]*count[k]*((u-1)**2-u*u*(1-z)*(with_critical-loss))/4
            assert direct == expanded and abs(direct) <= slope
            assert F(with_critical-loss,120) in (0,F(1,120))
            checks += 1

    mu = sum(mass*k/30 for k,mass in enumerate(fair_loss_mass(15)))
    lower = [4*(mu-F(3,32)-4*F(15548,10**5)/2**q-F(1,2**54)) for q in (12,35)]
    assert lower[0]>F(869,10**8) and lower[1]>F(616,10**6)
    pgf = sum(weight for weight,_,_ in joint_terms(z,u))
    tilt_mass = pgf + 4*F(23235,10**6)/2**35 + u**30/2**53 + 30*slope*F(5,10**11)
    rate = (30*PRE_JOIN_FRACTION*log_bounds(z)[0] - log_bounds(tilt_mass)[1]
            - 60*log_bounds(F(2))[1]/DEGREE)
    assert rate > F(28,10**14)
    return checks,[float(v) for v in lower],float(slope),float(rate)


def coherent_success_and_moments():
    # Every false-pivot bank of this print has opposite literal truths for the given exterior.
    # Complementing every exterior simultaneously keeps them opposite. All site means then vanish.
    lift = IndexedPauliLift([(1,5,-6),(-1,2,-3),(4,-3,5),(-4,-6,2)],1)
    rows = [row for block in range(2) for index in range(lift.repeats) for row in lift.star(block,index)]
    ids = {abs(v) for row in rows for v in row}
    words = [{v:(flip if v<=lift.offset else 1) for v in ids} for flip in (0,1)]
    for word in words:
        assert all(any(word[abs(v)]^(v<0) for v in row) for row in rows)
    assert all(((-1)**words[0][v] + (-1)**words[1][v]) == 0 for v in ids if v<=lift.offset)
    scores = [hidden_scores(rows,word,7813+i) for i,word in enumerate(words)]
    assert all(all(loss==0 for _,loss in pair) for pair in scores)

    # Uniform even parity on n named signs is (n-1)-wise independent yet globally constrained.
    counts = Counter()
    for n in range(3,19):
        for h in range(1,n//2+1):
            if 2*h >= n:
                continue
            power = 2*h
            even = sum(F(comb(n,k),2**(n-1))*F(n-2*k,n)**power for k in range(0,n+1,2))
            iid = sum(F(comb(n,k),2**n)*F(n-2*k,n)**power for k in range(n+1))
            assert iid == even <= 2*factorial(h)*F(2,n)**h
            counts[n] += 1
    return scores,sum(counts.values())


def finite_circuit_correlations():
    # Affine CNOT circuits on fair seeds and named constants. The worst-case light cones
    # count every input wire, including constants. Dependence outside intersecting cones is zero.
    rng = Random(718801)
    checked = 0
    for n in (6,8,10):
        for depth in range(4):
            for repeat in range(6):
                masks = [1<<i if (i+repeat)%3==0 else 0 for i in range(n)]
                cones = [1<<i for i in range(n)]
                for _ in range(depth):
                    order = rng.sample(range(n),n)
                    for a,b in zip(order[::2],order[1::2]):
                        masks[b] ^= masks[a]
                        cones[a] = cones[b] = cones[a] | cones[b]
                for i in range(n):
                    related = sum(bool(cones[i]&other) for other in cones)
                    assert related<=4**depth
                    for j in range(n):
                        # A nonconstant character has zero expectation on the independent seeds.
                        cov = int(masks[i]==masks[j])-int(masks[i]==0)*int(masks[j]==0)
                        assert not cov or cones[i]&cones[j]
                        checked += 1
                variance = F(sum(int(x==y)-int(x==0)*int(y==0) for x in masks for y in masks),n*n)
                assert variance <= F(4**depth,n)
    for n in range(2,257):
        full = [1] + [0]*(n-1)
        layers = 0
        width = 1
        while width<n:
            for i in range(min(width,n-width)):
                full[width+i] ^= full[i]
            width *= 2
            layers += 1
        assert layers==(n-1).bit_length() and all(full)
    return checked,255


if __name__ == "__main__":
    print("Weighted folded edges, conditional roundings and old correlations",genuine_scalar_reads())
    print("Local influences, complete thresholds, tilt slope and fixed-degree exponent",verifier_influences())
    print("Two hidden scores per correlated word, bounded independence moments",coherent_success_and_moments())
    print("Finite circuit covariance identities and coherent fanout sizes",finite_circuit_correlations())
