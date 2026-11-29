"""Check copied signs on the actual folded support, including opposed banks and nonidentical read tables."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_pivots_from_received_row_parities import faces
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_unconditioned_three_occurrence_native_sources import transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    COST_TILT,COUNT_TILT,DEGREE,PRE_JOIN_FRACTION,log_bounds,
)
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities,selected_literal_parities,verify
from pauli_pair_scores_on_balanced_stars import bank_weights
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint,IndexedPauliLift,native_pauli_extension,row_choices
from rounding_named_pauli_clause_measurements import multiply,ordinary_loss,symplectic
from two_bank_pauli_prices_for_the_folded_sat_test import bank_score_coefficients,certified_secant


def actual_atoms():
    laws = faces()
    for (missing,u,f),law in sorted(laws.items()):
        for (a,b),(phase,weight) in sorted(law.items()):
            # Old raw mask label zero is a real address, translated to positive integer one.
            yield missing,u,f-1,a+1,b+1,phase,weight


def exact_mixed_moments():
    source = list(actual_atoms())
    rng = Random(30471)
    k = 2
    d2 = 4**k
    names = sorted({v for _,_,_,a,b,_,_ in source for v in (a,b)})
    tables = {(v,q):tuple(rng.choice((-1,1)) for _ in range(2)) for v in names for q in range(d2)}
    atoms = rng.sample(source,144)
    comparisons = reads = 0
    # Each local law includes both endpoint orders and both exterior-complement records.
    for _,_,sigma,x,y,bit,_ in atoms:
        for Q,eta in product(range(d2),range(2)):
            even = odd = 0
            observed = Counter()
            active = [a for a in range(d2) if not symplectic(a,Q,k)]
            for orientation in (0,1):
                a_name,b_name = (x,y) if orientation==0 else (y,x)
                for a in active:
                    b = a^Q
                    f = tables[a_name,a]
                    g = tables[b_name,b]
                    even += (-1)**bit*sum(f)*sum(g)
                    odd += (-1)**(1^sigma^eta^(multiply(a,b,k)//2))*(f[0]-f[1])*(g[0]-g[1])
                    for rev,s in product((0,1),repeat=2):
                        left_neg = rev^(bit if orientation else 0)
                        right_neg = rev^(0 if orientation else bit)
                        target = 1^sigma^left_neg^right_neg
                        t = s^eta^target^(multiply(a,b,k)//2)
                        observed[(-1)**left_neg*f[s],(-1)**right_neg*g[t]] += 1
                        reads += 1
            n = sum(observed.values())
            assert sum(i*c for (i,j),c in observed.items())==sum(j*c for (i,j),c in observed.items())==0
            assert F(sum(i*j*c for (i,j),c in observed.items()),n)==F(even+odd,8*len(active))
            comparisons += 1
    return len(source),comparisons,reads


def signed_polarization():
    rng = Random(1045)
    lp = list(actual_atoms())
    checked = 0
    for _ in range(8):
        f = {v:F(rng.randrange(-8,9),8) for _,_,_,a,b,_,_ in lp for v in (a,b)}
        g = {v:F(rng.randrange(-8,9),8) for v in f}
        plus = {v:(f[v]+g[v])/2 for v in f}
        minus = {v:(f[v]-g[v])/2 for v in f}
        for missing,u,sigma in product(range(1,6),range(3),range(2)):
            rows = [(a,b,(-1)**p*w) for m,j,h,a,b,p,w in lp if (m,j,h)==(missing,u,sigma)]
            direct = sum(w*(f[a]*g[b]+g[a]*f[b])/2 for a,b,w in rows)
            assert direct==sum(w*(plus[a]*plus[b]-minus[a]*minus[b]) for a,b,w in rows)
            checked += 1
    return checked


def bank_checks():
    points = 0
    results = []
    for tilted in (False,True):
        n = 15
        coefficients = bank_score_coefficients(n,tilted)
        base,_,upper,ratios = certified_secant(n,tilted)
        assert ratios[0]==upper and len(ratios)==960
        for a,b in product((F(-1),F(-1,3),F(0),F(2,5),F(1)),repeat=2):
            u = COUNT_TILT if tilted else F(1)
            truth = 0
            for eta in (-1,1):
                x = bank_weights(n,(1+eta*a)/4,u)
                y = bank_weights(n,(1+eta*b)/4,u)
                truth += sum(l*r*(COST_TILT**min(i,j)/u**30 if tilted else F(min(i,j),30))
                             for i,l in enumerate(x) for j,r in enumerate(y))/2
            value = sum(c*a**i*b**j for i,row in enumerate(coefficients)
                        for j,c in enumerate(row) if (i+j)%2==0)
            assert truth==value
            assert (value-base if tilted else base-value)<=upper*(a*a+b*b)/2
            points += 1
        results.append((base,upper))
    (mean,c),(pgf,ch) = results
    assert c < F(15548,100000) and ch < F(23235,10**6)
    contamination = F(1,2**53)
    deterministic = mean-4*c/(2**12)-contamination/2
    rate = (30*PRE_JOIN_FRACTION*log_bounds(COST_TILT)[0]
            -log_bounds(pgf+4*ch/(2**35)+COUNT_TILT**30*contamination)[1]
            -60*log_bounds(F(2))[1]/DEGREE)
    assert deterministic>F(3,32)+F(2,10**6) and rate>F(22,10**13)
    return points,float(deterministic),float(rate)


def check_native_tables(rows,table,k):
    results = []
    for decorated in (False,True):
        native,ops,masks = native_pauli_extension(rows,table,k,decorated)
        observed,gauge = transformed(native,Random(6140+decorated))
        signed_ops = {abs(gauge[v]):(p,s^(gauge[v]<0)) for v,(p,s) in ops.items()}
        selected = {}
        for row,mask in zip(native,masks):
            image = [gauge[abs(v)]*(-1 if v<0 else 1) for v in row]
            selected[frozenset(image)] = {abs(v) for i,v in enumerate(image) if mask>>i&1}
        observed_masks = [sum(1<<i for i,v in enumerate(row) if abs(v) in selected[frozenset(row)])
                          for row in observed]
        assert verify(observed,selected_literal_parities(observed,observed_masks),k,signed_ops)
        results.append(len(observed))
    return results


def folded_prints():
    rng = Random(942168)
    by_face = {}
    for missing,u,sigma,a,b,p,w in actual_atoms():
        by_face.setdefault((u,sigma),[]).append((a,b,p,w))
    reports = []
    for k in (2,12,35):
        printer = FoldedStarPrint(k)
        old = {a:((a-1)&1) for rows in by_face.values() for v,w,_,_ in rows for a in (v,w)}
        for i in range(18):
            u = i%3
            Q = rng.randrange(4**k)
            eta = rng.randrange(2)
            pivot = 1000+u
            old[pivot] = 1
            rows = []
            all_indices = rng.sample(range(60),60)
            for j in range(30):
                sigma = int(j>=15)
                a,b,phase,_ = rng.choice(by_face[u,sigma])
                flip = rng.randrange(2)
                pair = ((-1)**flip*a,(-1)**(flip^phase)*b)
                if rng.randrange(2):
                    pair = pair[::-1]
                axis = rng.randrange(4**k)
                while symplectic(axis,Q,k):
                    axis = rng.randrange(4**k)
                rows.append((sigma,*pair,tuple(all_indices[2*j:2*j+2]),axis,rng.randrange(2)))
            # Reuse names across separate, genuine copies of the same indexed tuple.
            for _ in range(2):
                printer.star(pivot,Q,eta,rows)
        out,old_rows = printer.clauses,printer.parents
        constraints = full_literal_parities(out)
        assert verify(out,constraints,k,printer.operators)
        word = printer.lift_word(old)
        assert ordinary_loss(old_rows,old)==ordinary_loss(out,word)==0
        even = 0
        for row,parent in zip(out,old_rows):
            truth = [word[abs(v)]^(v<0) for v in row]
            assert truth==[old[abs(v)]^(v<0) for v in parent]
            if not truth[0]:
                assert truth[1]!=truth[2]
            even += int(sum(truth)%2==0)
        index_uses = Counter(abs(v) for row in out for v in row[1:])
        assert min(index_uses.values())>=2
        hidden = hidden_scores(out,word,9471+k) if k==35 else []
        native_tables = check_native_tables(out,printer.operators,k) if k==35 else []
        reports.append((k,len(out),len(index_uses),even,hidden,native_tables))
    return reports


def address_multiplicities():
    base = [(1,3,-4),(-1,5,6),(2,4,5),(-2,-3,6)]
    lift = IndexedPauliLift(base,1)
    counts = Counter()
    rows = []
    for block in range(2):
        for address in range(lift.repeats):
            star = lift.star(block,address)
            p = lift.named_site(abs(star[0][0]))[1]
            pattern = tuple((lift.named_site(abs(a))[1],lift.named_site(abs(b))[1]) for _,a,b in star)
            counts[block,p,pattern] += 1
            rows.extend(star)
    table = {abs(v):lift.named_site(abs(v))[1] for row in rows for v in row}
    assert verify(rows,full_literal_parities(rows),1,table)
    for block,old_rows in enumerate(lift.groups.values()):
        for Q,sign in product(range(4),range(2)):
            choices = [row_choices(1,Q,sign,1^(p<0)^(a<0)^(b<0)) for p,a,b in old_rows]
            for pattern in product(*choices):
                assert counts[block,(Q,sign),pattern]==(4 if Q else 1)
    large = IndexedPauliLift([(1,i+2,i+32) for i in range(15)]
                             +[(-1,i+2,i+32) for i in range(15,30)],35)
    for address in (0,1,large.repeats//3,large.repeats-1):
        sample = large.star(0,address)
        ops = {abs(v):large.named_site(abs(v))[1] for row in sample for v in row}
        assert verify(sample,full_literal_parities(sample),35,ops)
    return len(rows),len(counts),len(table),large.repeats.bit_length()-1


if __name__=="__main__":
    print("Genuine weighted support types, copied pair laws and signed readouts",exact_mixed_moments())
    print("Polarized signed folded edge lists",signed_polarization())
    print("Symmetrized bank checks, 12-qubit NO price and 35-qubit rate",bank_checks())
    print("All indexed rows, distinct tuple classes, labels and full-width address bits",address_multiplicities())
    print("Register widths, printed clauses, shared names, honest even rows and hidden scores",folded_prints())
