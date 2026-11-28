"""Verify adaptive sign-query counts and an exact sampler on both cycle parities."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

from signed_path_thermal_query_threshold import binomial, proposal_counts


def transcript_check(n, r):
    k = n-r
    observed = defaultdict(Counter)
    for hidden in range(1 << n):
        remaining = list(range(n))
        answers = []
        total = 0
        for i in range(r):
            site = remaining.pop((i+2*total) % len(remaining))
            bit = (hidden >> site) & 1
            answers.append((site, bit))
            total += bit
        output = sum(1 << site for site in range(n) if (total+site) % 3 == 0)
        if output.bit_count() % 2:
            output ^= 1 << remaining[-1]
        errors = output ^ hidden
        known = sum((errors >> site) & 1 for site, _ in answers)
        unknown = errors.bit_count()-known
        observed[tuple(answers), hidden.bit_count()%2][known, unknown] += 1
    for (answers, parity), counts in observed.items():
        assert sum(counts.values()) == 1 << (k-1)
        assert sum(observed[answers, 1-parity].values()) == sum(counts.values())
        known_set = {known for known, _ in counts}
        assert len(known_set) == 1
        known = known_set.pop()
        for j in range(k+1):
            assert counts[known, j] == (comb(k, j) if (j+known)%2 == parity else 0)
    return 1 << n


def cap_atoms(n, r, hidden):
    k = n-r
    output = Counter()
    for queried in combinations(range(n), r):
        mask = sum(1 << i for i in queried)
        for j in range(r+1):
            query_count = Fraction(1, 2*(r+1)) + Fraction(j == 0, 2)
            unit = query_count / (comb(n,r)*comb(r,j)*(1 << (k-1)))
            for wrong in combinations(queried, j):
                written = (hidden & mask) ^ sum(1 << i for i in wrong)
                for y in range(1 << n):
                    if y.bit_count()%2 == 0 and y & mask == written:
                        output[y] += unit
    qs = proposal_counts(n, k)
    assert sum(output.values()) == 1
    for y, value in output.items():
        j = (y ^ hidden).bit_count()
        assert value == 2*qs[j]/comb(n,j)
    return len(output)


def exact_flag_atoms(n, p, hidden):
    # A flagged edge is unread. Its difference is uniform subject to the final
    # even-difference constraint, including the case of a single flagged edge.
    rho = 2*p*(1-p)
    tilt = p*p/(1-rho)
    flag_normalizer = (1-(1-2*rho)**n)/2
    true_parity = hidden.bit_count()%2
    target_normalizer = (1+(-1)**true_parity * (1-2*p)**n)/2
    even = [y for y in range(1 << n) if y.bit_count()%2 == 0]
    output = dict.fromkeys(even, Fraction(0))
    mean_unread = 0
    for unread in range(1 << n):
        size = unread.bit_count()
        if size%2 == 0:
            continue
        flag_mass = rho**size * (1-rho)**(n-size)/flag_normalizer
        mean_unread += size*flag_mass
        for y in even:
            wrong = ((y ^ hidden) & ~unread).bit_count()
            prob = tilt**wrong * (1-tilt)**(n-size-wrong)
            output[y] += flag_mass * prob / (1 << (size-1))
    assert sum(output.values()) == 1
    for y, value in output.items():
        j = (y ^ hidden).bit_count()
        assert value == p**j * (1-p)**(n-j) / target_normalizer
    assert mean_unread == n*rho*(1+(1-2*rho)**(n-1))/(1-(1-2*rho)**n)
    return len(even)


def balanced_polynomial(n, p):
    target = binomial(n, p)
    z = [sum(target[a::2]) for a in (0, 1)]
    coeff = [v/(2*z[i%2]) for i, v in enumerate(target)]
    assert sum(coeff[::2]) == sum(coeff[1::2]) == Fraction(1, 2)
    quotient = []
    for value in coeff[:-1]:
        quotient.append(2*value - (quotient[-1] if quotient else 0))
    assert sum(quotient) == 1 and min(quotient) >= 0 and quotient[-1] == 2*coeff[-1]
    derivative = sum(j*c*(-1)**(j-1) for j,c in enumerate(coeff) if j)
    u = 1-2*p
    assert derivative == n*p*(u**(n-1)+u**n)/(1-u**(2*n)) > 0


def parity_moments(n, k, p):
    target = binomial(n, p)
    counts = proposal_counts(n, k)
    contributions = [a*a/b for a, b in zip(target, counts)]
    z = [sum(target[parity::2]) for parity in (0, 1)]
    moments = [sum(contributions[parity::2])/(2*z[parity]**2) for parity in (0, 1)]
    path = sum(contributions)
    assert path == 2*sum(weight**2*c for weight, c in zip(z, moments))
    d = (1-2*p)**n
    assert path/(1+d*d) <= max(moments) <= 2*path/(1-d)**2
    return moments


if __name__ == "__main__":
    traces = sum(transcript_check(n, r) for n in range(3, 10) for r in range(n))
    cap = exact = 0
    for n in range(3, 7):
        for hidden in (0, 1, (1 << n)-1, sum(1 << i for i in range(0,n,2))):
            for r in range(n):
                cap += cap_atoms(n, r, hidden)
            for p in (Fraction(1, 8), Fraction(1, 4), Fraction(2, 5)):
                exact += exact_flag_atoms(n, p, hidden)
    for n, p in product(range(3, 21), (Fraction(1, 8), Fraction(1, 4), Fraction(2, 5))):
        balanced_polynomial(n, p)
        for k in range(1,n+1):
            parity_moments(n, k, p)
    print(f"Verified {traces} adaptive input traces, {cap} budgeted atoms and {exact} exact flagged atoms.")
    print("Checked 54 positive one-unread quotients and their simple roots at -1.")
    for n in (32, 128, 512):
        for k in (n//2, 3*n//4):
            values = parity_moments(n, k, Fraction(1, 4))
            print(f"{n} edges, {k} unread, p=1/4: even and odd moments " +
                  ", ".join(f"{float(v):.9g}" for v in values) + ".")
