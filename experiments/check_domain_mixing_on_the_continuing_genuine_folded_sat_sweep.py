"""Exact row-deletion comparisons, fourth-moment prices and ordinary trajectory scores."""

from collections import Counter
from fractions import Fraction as F
from math import factorial

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from first_polarized_fill_on_received_folded_socket_marks import affine_step, moments, score_at_stop


def thermal_constants():
    d = F(DEGREE,60)
    s = 1-2/d
    gamma_d = d*log_bounds(s/PENALTY)[0]
    assert gamma_d > F(4219,10000)
    log2 = log_bounds(F(2))[1]
    # H(p)-c p <= log(1+exp(-c)); use a lower bound on exp(c).
    c = 8-F(24,512)
    exp_lower = sum(c**j/factorial(j) for j in range(25))
    assert 1/exp_lower < F(36,100000)
    for old_power,new_power in ((9,7),(7,4),(4,3),(3,2)):
        high = F(1,2**new_power)
        chord = (1-(1-2*high)**4)/high
        assert chord > 1+old_power*log2
    assert 1-F(1,2)**4 > log2
    # A prescribed separated repair has the same socket law. Pay its union before Markov.
    beta_d = -d*log_bounds(PENALTY)[0]
    log_rate = F(36,100000)+F(1,10**6)+beta_d*F(1000001,1000000)/2**49-gamma_d/1000
    assert log_rate < -F(6,100000)
    plane = F(5464125,917504)
    bias_err = F(1,400)
    cost = (plane*(F(1,1000)+bias_err)+15*F(3667,16384)/10**6+
            F(15,10**6)+F(1,10**5)+F(1335,100000))
    assert cost < F(35,1000)
    return float(gamma_d),float(log_rate),float(cost)


def syndrome_representatives(n, rows):
    representatives = {}
    for word in range(1<<n):
        label = tuple((word & m).bit_count()%2 for m,_ in rows)
        representatives.setdefault(label,word)
    return list(representatives.values())


def auxiliary_flow(words, rows, t, removed=()):
    """Unnormalized stationary pair flows, including the term with all removed rows closed."""
    n = len(words)
    correct = [sum(1<<j for j,(m,b) in enumerate(rows) if (x&m).bit_count()%2==b)
               for x in words]
    closed = sum(1<<j for j in removed)
    total = [[0]*n for x in words]
    clean = [[0]*n for x in words]
    p,q = t.numerator,t.denominator
    for f in range(1<<len(rows)):
        solutions = [i for i,mask in enumerate(correct) if mask & f == f]
        if not solutions:
            continue
        opened = f.bit_count()
        assert n % len(solutions) == 0
        increment = (q-p)**opened*p**(len(rows)-opened)*(n//len(solutions))
        for i in solutions:
            for j in solutions:
                total[i][j] += increment
                if not (closed & f):
                    clean[i][j] += increment
    scale = n*q**len(rows)
    total = [[F(x,scale) for x in row] for row in total]
    clean = [[F(x,scale) for x in row] for row in clean]
    weights = [t**(len(rows)-mask.bit_count()) for mask in correct]
    assert list(map(sum,total))==weights
    return weights,total,clean


def positive_semidefinite(matrix):
    """Exact PSD by successive Schur complements, including singular diagonal pivots."""
    d = len(matrix)
    assert all(matrix[i][j]==matrix[j][i] for i in range(d) for j in range(i))
    pivots = 0
    for i in range(d):
        diag = matrix[i][i]
        assert diag>=0
        if diag==0:
            assert all(matrix[i][j]==0 for j in range(i+1,d))
            continue
        pivots += 1
        for j in range(i+1,d):
            for k in range(j,d):
                matrix[k][j] -= matrix[j][i]*matrix[k][i]/diag
                matrix[j][k] = matrix[k][j]
    return pivots


def exact_flows():
    # Two physical four-site domains. Two crossing masks meet both. Parallel signs can oppose.
    left,right = 15,240
    bridging = (51,85)
    entries = matrices = 0
    for frame in range(8):
        primary = [(left,0),(left,frame&1),(right,1),(right,(frame>>1)&1)]
        cross = [(bridging[0],frame&1),(bridging[0],1),(bridging[1],(frame>>2)&1)]
        rows = primary+cross
        words = syndrome_representatives(8,rows)
        for t in (F(1,4),F(3,5),PENALTY):
            w,g,closed = auxiliary_flow(words,rows,t,range(len(primary),len(rows)))
            w0,g0,_ = auxiliary_flow(words,primary,t)
            deleted_loss = [sum((x&m).bit_count()%2!=b for m,b in cross) for x in words]
            kappa = len(cross)-min(deleted_loss)
            gaps = []
            for mask in (left,right):
                counts = Counter(sign for m,sign in primary if m==mask)
                gaps.append((t**counts[0]+t**counts[1])/2)
            gap = t**kappa*min(gaps)
            z = sum(w)
            form = []
            for i in range(len(words)):
                v = []
                for j in range(len(words)):
                    assert closed[i][j]==t**len(cross)*g0[i][j]<=g[i][j]
                    assert w[i]==w0[i]*t**deleted_loss[i]
                    diagonal = w[i] if i==j else 0
                    v.append(diagonal-g[i][j]-gap*(diagonal-w[i]*w[j]/z))
                    entries += 1
                form.append(v)
            positive_semidefinite(form)
            matrices += 1
    # An equal opposed quartet has constant energy and a genuinely slow parity coordinate.
    for t in (F(1,3),F(4,5),PENALTY):
        for multiplicity in range(1,9):
            rows = [(15,0),(15,1)]*multiplicity
            w,g,_ = auxiliary_flow([0,1],rows,t)
            assert g[0][1]/w[0]+g[1][0]/w[1] == t**multiplicity
    return matrices,entries,24


def genuine_counts():
    # At fixed parameters, equal group masses before the tuple ceiling differ afterwards by <=1+tau.
    tau = F(1,256)
    tested = 0
    for groups in (2,5,11,37):
        pivot_lists = [3,7,12]
        total_stubs = 2*groups*sum(pivot_lists)
        copies = total_stubs**29*256
        by_pivot = [((copies+length**29-1)//length**29)*length**30 for length in pivot_lists]
        mass = sum(by_pivot)
        assert copies*sum(pivot_lists) <= mass <= (1+tau)*copies*sum(pivot_lists)
        assert F(mass,groups*mass)==F(1,groups)
        for length in pivot_lists:
            assert (copies+length**29-1)//length**29 >= F(total_stubs,length)**29/tau
            tested += 1
    return tested


def full_degree_trajectory():
    outputs = []
    for seed,stop in ((8719,5),(3491,8)):
        lift = FoldedLift(seed)
        previous = word = lift.rng.getrandbits(lift.names)
        seen = set()
        for step in range(stop):
            new,_ = affine_step(lift,word,previous,seen)
            previous,word = word,new
        s,r = moments(lift,word)
        scores,private = score_at_stop(lift,word,seen,950113+seed)
        outputs.append((seed,stop,len(seen),s,r,scores,private))
    return outputs


if __name__ == "__main__":
    print("thermal tilt, log tail and native cost",thermal_constants(),flush=True)
    print("exact PSD matrices, flow comparisons and sharp opposed gaps",exact_flows(),flush=True)
    print("literal tuple multiplicities",genuine_counts(),flush=True)
    print("unmodified full-degree words and native scores",full_degree_trajectory())
