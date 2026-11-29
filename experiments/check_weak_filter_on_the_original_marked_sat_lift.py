"""Exact numerical margins, syndrome amplitudes and hard-message label recovery."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, log_bounds


def log_interval(x):
    """Use the log series in [1,2] even for the small entropy arguments."""
    x = F(x)
    power = x.numerator.bit_length()-x.denominator.bit_length()
    unit = F(2)**power
    if x < unit:
        power -= 1
        unit /= 2
    l2,u2 = log_bounds(F(2))
    low,high = log_bounds(x/unit)
    return low+min(power*l2,power*u2), high+max(power*l2,power*u2)


def entropy_upper(x):
    return -x*log_interval(x)[0]-(1-x)*log_interval(1-x)[0]


def margins():
    d = DEGREE
    t = F(1,98304)
    p = t*t/(1+t*t)
    epsilon = F(1,2**48)
    l2,u2 = log_interval(2)
    beta = 2*log_interval((1+t)/(1-t))[0]
    ideal = beta*(F(3,10)-epsilon)-60*u2/d
    norm = (2*log_interval(1+t)[0]-log_interval(1+t*t)[1]
            -2*epsilon*log_interval((1+t)/(1-t))[1]-60*u2/d)
    assert ideal > F(1,2000000) and norm > F(1,120000)
    assert d**3*p*p+3*d*p < F(1,2)
    assert 6*d*d*p/2**16 < 1 and d*p < F(1,1024)
    uniform = l2-entropy_upper(F(17,50))
    sparse = 60*entropy_upper(F(1,12288))
    cutoff = (F(5,4)*log_interval(F(5,4))[0]-F(1,4))/1024
    assert min(uniform-sparse,cutoff) > F(1,40000)
    # Splitting each local amplitude into equal roots keeps the ideal law.
    copies = 1 << 24
    assert 4*d*t*t/copies <= F(1,2**33)
    site_entropy = 60*entropy_upper(F(2,15*2**33))
    assert F(1,4800000)-site_entropy > F(1,2**35)
    assert (2*l2-1)/2**33 > F(1,2**35)
    one = [F(comb(15,i)*3**(15-i),4**15) for i in range(16)]
    baseline = sum(min(i,j)*a*b for i,a in enumerate(one) for j,b in enumerate(one))
    gap = baseline-F(45,16)-F(60,30000)
    assert gap > 0 and gap*gap/30 > F(1,4800000)
    return [float(v) for v in (ideal,norm,d**3*p*p+3*d*p,uniform-sparse,cutoff,site_entropy)]


def directed_label_estimates(columns, syndrome, *, burn=16, majority=1):
    """Directed extrinsic hard decisions with three children per marked comparison."""
    if any(col.bit_count()!=4 for col in columns) or burn+majority < 1:
        raise ValueError("expected four distinct sites per mark and at least one round")
    sites = []
    for col in columns:
        row = []
        while col:
            bit = col & -col
            row.append(bit)
            col ^= bit
        sites.append(row)
    sent = [[0]*4 for _ in sites]
    for step in range(burn+majority):
        parities = Counter()
        for row, predictions in zip(sites,sent):
            for site,bit in zip(row,predictions):
                parities[site] ^= bit
        next_sent = []
        threshold = 3 if step < burn else 2
        for row, predictions in zip(sites,sent):
            incoming = [int(bool(syndrome & site)) ^ parities[site] ^ old
                        for site,old in zip(row,predictions)]
            total = sum(incoming)
            next_sent.append([int(total-v >= threshold) for v in incoming])
        sent = next_sent
    return sites, sent


def decode_labels(columns, syndrome, *, burn=16, majority=1):
    # Each directed output is already a root estimate omitting its specified check.
    _,sent = directed_label_estimates(columns,syndrome,burn=burn,majority=majority)
    return sum(row[-1] << i for i,row in enumerate(sent))


def syndrome(columns, e):
    result = 0
    for j,a in enumerate(columns):
        if e & (1 << j):
            result ^= a
    return result


def decoder_controls():
    rng = Random(34217)
    trials = 0
    for k in range(3,12):
        # A Tanner path: each four-site row has two private checks, including at the ends.
        rows = [(1<<j) | (1<<(j+1)) | (1<<(k+1+2*j)) | (1<<(k+2+2*j)) for j in range(k)]
        perm = list(range(3*k+1))
        rng.shuffle(perm)
        rows = [sum(1 << perm[j] for j in range(3*k+1) if a & (1<<j)) for a in rows]
        for e in range(1 << k):
            assert decode_labels(rows,syndrome(rows,e),burn=1,majority=k+1)==e
            trials += 1
    # Exact probabilities for one AND or majority update, separately for both root bits.
    choices = 0
    for p,q in product((F(1,100),F(1,7),F(1,2)),(F(1,80),F(1,8),F(1,3))):
        for threshold in (2,3):
            total = F(0)
            for bit in (0,1):
                for errors in product(range(2),repeat=3):
                    suggestions = [bit ^ e for e in errors]
                    failure = (sum(suggestions)>=threshold)!=bit
                    total += failure*(p if bit else 1-p)*q**sum(errors)*(1-q)**(3-sum(errors))
            expected = ((1-p)*q**3+p*(1-(1-q)**3) if threshold==3 else 3*q*q-2*q**3)
            assert total==expected
            choices += 16
    return trials,choices


def bucket_sums(rows, signs, denominator):
    amp, mass = Counter(),Counter()
    for e in range(1<<len(rows)):
        s = syndrome(rows,e)
        weight = denominator**(len(rows)-e.bit_count())
        amp[s] += (-1 if (e & signs).bit_count()%2 else 1)*weight
        mass[s] += weight*weight
    return amp,mass


def interference_controls():
    rng = Random(40891)
    atoms = conversions = 0
    for n in range(2,8):
        for _ in range(20):
            k = rng.randrange(3,10)
            rows = [rng.randrange(1,1 << n) for _ in range(k)]
            signs = rng.randrange(1<<k)
            den = rng.choice((2,3,7,98304))
            amp,mass = bucket_sums(rows,signs,den)
            norm = sum(v*v for v in amp.values())
            total_mass = (den*den+1)**k
            assert sum(mass.values())==total_mass
            ideal = []
            for x in range(1<<n):
                value = prod(den+(-1)**(((a & x).bit_count()+(signs>>j))%2) for j,a in enumerate(rows))
                assert sum(z*(-1)**((s & x).bit_count()%2) for s,z in amp.items())==value
                ideal.append(value*value)
                atoms += 1
            assert sum(ideal)==(1<<n)*norm
            max_success = min(F(mass[s]*norm,total_mass*v*v) for s,v in amp.items() if v)
            assert 0 < max_success <= 1
            cap = [F(mass[s],total_mass)-max_success*F(v*v,norm) for s,v in amp.items() if v]
            assert min(cap)==0
            conversions += 1
    for den,copies in product((3,7,31,98304),(2,3,4)):
        fine = F(1,den)
        ratio = ((1-fine)/(1+fine))**copies
        coarse = (1-ratio)/(1+ratio)
        probability = lambda t: t*t/(1+t*t)
        effective = (1-(1-2*probability(fine))**copies)/2
        assert effective < probability(coarse) and (1-coarse)/(1+coarse)==ratio
    return atoms,conversions,12


if __name__=="__main__":
    print("Original ideal, norm, decoder contraction, support and refined constants",margins())
    print("Whole label decodes and exact message branches",decoder_controls())
    print("Literal Fourier word amplitudes, optimal erasure caps and exact factor refinements",
          interference_controls())
