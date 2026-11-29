"""Independent Fourier sums, Gaussian enclosures, signed branch products and full words."""

from fractions import Fraction as F
from itertools import combinations,product
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_gaussian_witnesses_on_signed_ordinary_triples import asin_small,atan_small
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from cross_row_gaussian_waves_on_balanced_pivot_stars import (
    CrossRowWave,calibration,finite_price,gaussian_terms,matrix_parameters,pair_type,
    passing_printed,price_from_covariance,profile,second_order_matrix,square_weights,
    symmetric_rule_floor,walsh)
from exterior_pair_waves_before_pivot_repair import inner
from high_girth_tables_for_balanced_pivot_sources import optimal_word


def literal_fourier():
    checks = quartics = 0
    for n in range(1,4):
        sites = 4*n
        scores = []
        for word in range(1 << sites):
            failed = [int((word >> (2*j)) & 3==0) for j in range(2*n)]
            scores.append(min(sum(failed[:n]),sum(failed[n:])))
        for bit in range(sites):
            for i in range(1 << sites):
                if not (i>>bit)&1:
                    j = i | (1 << bit)
                    scores[i],scores[j] = scores[i]+scores[j],scores[i]-scores[j]
        for mask,x in enumerate(scores):
            touched = [j for j in range(2*n) if (mask >> (2*j)) & 3]
            a = sum(j<n for j in touched)
            assert F(x,1 << sites)==walsh(n,a,len(touched)-a)
            checks += 1
        for cov in [(F(1,40),F(-1,70),F(1,110)),(F(-3,500),F(7,1024),F(-9,256))]:
            twos = fours = 0
            def rho(i,j):
                return cov[pair_type(i,j,n)]
            for i,j in combinations(range(sites),2):
                twos += scores[(1 << i)|(1 << j)]*rho(i,j)
            for i,j,k,l in combinations(range(sites),4):
                term = rho(i,j)*rho(k,l)+rho(i,k)*rho(j,l)+rho(i,l)*rho(j,k)
                fours += scores[(1 << i)|(1 << j)|(1 << k)|(1 << l)]*term
                quartics += 1
            assert gaussian_terms(n,cov)==[twos/(1 << sites),fours/(1 << sites)]
    return checks,quartics


def independent_pair_prices():
    a,b = atan_small(F(1,5)),atan_small(F(1,239))
    pi = (16*a[0]-4*b[1],16*a[1]-4*b[0])
    checks = 0
    for n,r in product((1,2,4,15),[F(k,64) for k in (-4,-2,-1,0,1,2,4)]):
        angles = (0,0) if not r else asin_small(abs(r))
        signed = [t*(1 if r>=0 else -1)/(2*p) for t in angles for p in pi]
        p_lo,p_hi = F(1,4)+min(signed),F(1,4)+max(signed)
        lower,upper,_ = price_from_covariance(n,(r,0,0),[(r,2*n),(-r,2*n)])
        assert lower<=common_price(n,p_lo)<=common_price(n,p_hi)<=upper
        checks += 1
    return checks


def direct_branch_grams():
    n,mate = 15,10
    w,B,_,_ = matrix_parameters(n,mate)
    rng = Random(3037)
    checks = 0
    for j,r in ((1,1),(2,2),(92,64)):
        degree = 1+w*j*j
        shellroot = w*j
        cov,_ = profile(n,mate,degree,r)
        # The sixty disjoint directions at every shell have independent variance one.
        # Include the focal port signs, so that products also test the sign transport.
        signs = [rng.choice((-1,1)) for i in range(60)]
        t = [[0 if i==k else signs[i]*signs[k]*B[pair_type(i,k,n)] for k in range(60)] for i in range(60)]
        A = [(h+1)*(r+1-h)*shellroot for h in range(r+1)]
        C = [(h+2)*(r-h) for h in range(r+1)]
        aa,ac,cc = sum(x*x for x in A),sum(x*y for x,y in zip(A,C)),sum(y*y for y in C)
        norm = aa+w*cc
        for i in range(60):
            for k in range(i+1):
                dot = (aa if i==k else 0)+2*ac*t[i][k]+cc*sum(x*y for x,y in zip(t[i],t[k]))
                if i==k:
                    assert dot==norm
                else:
                    assert F(signs[i]*signs[k]*dot,norm)==cov[pair_type(i,k,n)]
                checks += 1
        for deficit in (0,1,degree//2,degree-1):
            assert sum(x*x for x in square_weights(deficit*w))==w*deficit
    return checks


def prices():
    tested = 0
    for j in range(1,93):
        for actual in (1+158*j*j,2+158*(j-1)**2):
            degree,r = calibration(actual)
            assert degree>=actual and r<=64 and finite_price(15,10,degree,r)[1]<F(3,32)
            tested += 1
    low,high,tail = finite_price(15,10,1337313,64)
    assert F(-307,10**9)<low-F(3,32)<high-F(3,32)<F(-264,10**9) and tail<F(19,10**9)
    assert symmetric_rule_floor(1352000)>F(3,32)+F(18,10**9)
    assert symmetric_rule_floor(29236594)>F(3,32)+F(1209,10**7)
    # Examine all degree choices at the two-sided endpoints without a floating-point root.
    q = second_order_matrix()
    assert q[0][0]>F(7,1000)
    assert q[0][0]*q[1][1]-q[0][1]**2>F(8,1000)
    det = sum(q[0][i]*(q[1][(i+1)%3]*q[2][(i+2)%3]-q[1][(i+2)%3]*q[2][(i+1)%3]) for i in range(3))
    assert F(33,10**6)<det<F(34,10**6)
    return tested,[(x*10**12).__floor__() for x in (low-F(3,32),high-F(3,32),tail)]


def complete_bipartite_stars():
    """The 3,600 ext names are all used on both shores of a signed K60,60 pivot layout."""
    n = 60
    rng = Random(21217)
    rows = []
    for i in range(2*n):
        p = n*n+1+i
        neighbors = [1+(i*n+j if i<n else j*n+i-n) for j in range(n)]
        rng.shuffle(neighbors)
        for bank in range(2):
            signs = [0,1,2,3]*3+[0,1,3]
            rng.shuffle(signs)
            for j,code in enumerate(signs):
                u,v = neighbors[30*bank+2*j:30*bank+2*j+2]
                rows.append((p if bank==0 else -p,-u if code&1 else u,-v if code&2 else v))
    return rows


def real_grams_and_words():
    rows = complete_bipartite_stars()
    model = CrossRowWave(rows)
    assert (model.degree,model.radius)==(159,1)
    cov,_ = profile(15,10,159,1)
    for bit in (0,1):
        word = optimal_word(model.rows,dict.fromkeys(model.labels,bit))
        assert literal_score(rows,word)==480
    checked = 0
    for f in list(model.slots)[::19]:
        group = model.slots[f]
        norm = inner(model.forms[abs(group[0])],model.forms[abs(group[0])])
        for i,a in enumerate(group):
            for j,b in enumerate(group[:i+1]):
                dot = inner(model.forms[abs(a)],model.forms[abs(b)])
                expected = 1 if i==j else cov[pair_type(i,j,15)]
                assert F(dot*(1 if (a<0)==(b<0) else -1),norm)==expected
                checked += 1
    word = model.passing_word()
    result = [literal_score(rows,word)]
    assert set(word)=={abs(v) for row in rows for v in row}
    physical = []
    for decorated in (False,True):
        printed = [row for bank in print_native(rows,decorated)[2] for row in bank]
        named,_ = transformed(printed,Random(6437+decorated))
        full,value = passing_printed(named)
        assert set(full)=={abs(v) for row in named for v in row}
        assert literal_score(named,full)==value
        result.append(value)
        physical.append(len(named))
    assert all(32*x<3*len(rows) for x in result)
    try:
        CrossRowWave(rows,degree=159,radius=2)
    except ValueError as exc:
        assert "short cycle" in str(exc)
    else:
        raise AssertionError("K60,60 gave an unexpected tree at the next radius")
    return checked,len(rows),physical,result


if __name__=="__main__":
    print("literal Fourier coefficients and direct four-distinct-site contractions",literal_fourier())
    print("independently integrated pair prices",independent_pair_prices())
    print("disjoint branch Gram entries at three scales",direct_branch_grams())
    print("degree brackets, lower and upper excess and tail at scale 10^12",prices())
    print("signed native Grams, old and complete print sizes and losses",real_grams_and_words())
