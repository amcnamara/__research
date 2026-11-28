"""Exact full-law and stopping-dual checks for three signed paths in parallel."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def path_masks(length):
    block = (1 << length) - 1
    return [block << (i * length) for i in range(3)]


def spin_differences(length):
    # The two endpoints have labels 0 and 1. Internal vertices are private.
    paths = [[0, *range(2+i*(length-1), 2+(i+1)*(length-1)), 1] for i in range(3)]
    edges = [(a, b) for path in paths for a, b in zip(path, path[1:])]
    return [sum((((word >> a) ^ (word >> b)) & 1) << i for i, (a, b) in enumerate(edges))
            for word in range(1 << (3*length-1))]


def sector(word, masks):
    a, b, c = ((word & mask).bit_count() % 2 for mask in masks)
    return (a ^ b) + 2*(a ^ c)


def quantities(length, p):
    u = 1-2*p
    r = u**length
    denominator = (1+3*r*r)*(1-r*r)
    naive = 3*length*(u-2*r**4*(1-u*u)/(u*denominator))
    parity = -2*r**3/(1+3*r*r)
    return u, r, denominator, naive, parity


def mask_weight(length, u, counts):
    r = u**length
    denominator = (1+3*r*r)*(1-r*r)
    base = (1-u)**sum(counts) * u**(3*length-sum(counts))
    correction = 1+2*r*r - sum((-u)**(counts[i]+counts[j])
                                for i, j in ((0,1), (0,2), (1,2)))
    return base*correction/denominator


def main_weight(length, p, counts, repaired):
    u, r, denominator, _, _ = quantities(length,p)
    if sum(x > 0 for x in counts) < 2:
        return Fraction(0)
    if not repaired:
        return (1-u)**sum(counts)*u**(3*length-sum(counts))/(1+3*r*r)
    reserve = Fraction(0)
    for i in range(3):
        if counts[(i+1) % 3] == counts[(i+2) % 3] == 1:
            arm_mass = (1-u)**counts[i]*u**(length-counts[i])
            reserve += 8*r**3*arm_mass/(denominator*length**2)
    return mask_weight(length,u,counts)-reserve


def verify_dual(n):
    columns = 0
    prices = [2*j + 2*(-1)**j for j in range(n+1)]
    for unread in range(n+1):
        for observed_errors in range(n-unread+1):
            total = sum(comb(unread,j)*prices[observed_errors+j] for j in range(unread+1))
            assert total >= unread*(1 << unread)
            columns += 1
    return columns


def residual_atom(length, p, counts, repaired, normalized):
    u, r, denominator, _, _ = quantities(length,p)
    arm_laws = [p**c*(1-p)**(length-c) for c in counts]
    if not repaired:
        # Conditional on a raw error, every error site must have been flagged.
        # A zero site is flagged with probability p/(1-p).
        empty = [Fraction(0) if c else (1-p/(1-p))**length for c in counts]
        deficient = sum(empty[i]*empty[j] for i,j in ((0,1),(0,2),(1,2))) - 2*prod(empty)
        return normalized - prod(arm_laws)*(1-deficient)/(1+3*r*r)
    total = 4*r**3/(1+3*r*r) if sum(counts)==0 else Fraction(0)
    single = [Fraction(1,2) if c==0 else Fraction(1,2*length) if c==1 else Fraction(0)
              for c in counts]
    for i, arm in enumerate(arm_laws):
        j, k = (i+1)%3, (i+2)%3
        if counts[j]+counts[k]==0:
            total += 2*r*r*(r*r-r*(-1)**counts[i])*arm/denominator
        total += 8*r**3*arm*single[j]*single[k]/denominator
    return total


def all_signings(length, p, repaired=False):
    n = 3*length
    size = 1 << n
    u, r, _, baseline, parity = quantities(length,p)
    masks = path_masks(length)
    spins = spin_differences(length)
    base = [p**word.bit_count()*(1-p)**(n-word.bit_count()) for word in range(size)]
    sectors = [sector(e,masks) for e in range(size)]
    normalizers = [sum(w for w,s in zip(base,sectors) if s==i) for i in range(4)]
    assert normalizers == [(1+3*r*r)/4] + [(1-r*r)/4]*3
    target = [w/(4*normalizers[s]) for w,s in zip(base,sectors)]
    partial = [Fraction(0)]*size
    main = read_cost = Fraction(0)
    for mask in range(size):
        counts = tuple((mask & part).bit_count() for part in masks)
        weight = main_weight(length,p,counts,repaired)
        assert weight >= 0
        if not weight:
            continue
        main += weight
        read_cost += weight*(n-mask.bit_count())
        error = mask
        while True:
            partial[error] += weight/(1 << mask.bit_count())
            if error == 0:
                break
            error = (error-1) & mask
    residual = [residual_atom(length,p,[(e & arm).bit_count() for arm in masks],repaired,target[e])
                for e in range(size)]
    assert all(a+b==t for a,b,t in zip(partial,residual,target))
    assert min(residual) >= 0 and sum(residual) == 1-main
    assert all(sum(v for v,s in zip(residual,sectors) if s==i) == (1-main)/4 for i in range(4))
    if repaired:
        expected = r**3 * (4/(1+3*r*r) + 24/((1+3*r*r)*(1-r*r)))
        assert 1-main == expected
    else:
        assert 1-main == (6*r*r-2*r**3)/(1+3*r*r)

    # Uniform parity completion of a rank-two mask multiplies its cube law by
    # four; choosing a fair root divides each difference atom between two spins.
    diff_words = sorted(set(spins))
    assert len(spins) == 2*len(diff_words) and all(sectors[d]==0 for d in diff_words)
    assert len(diff_words)*4 == size
    total_errors = total_parity = Fraction(0)
    for hidden in range(size):
        normalizer = sum(base[hidden ^ d] for d in diff_words)
        assert normalizer == normalizers[sectors[hidden]]
        for diff in spins:
            error = diff ^ hidden
            exact_spin = base[error]/(2*normalizer)
            branch = 2*partial[error]
            rejection = 2*residual[error]
            assert branch+rejection == exact_spin
            total_parity += exact_spin*((-1)**error.bit_count())
            total_errors += exact_spin*error.bit_count()
    assert total_parity/size == parity
    assert n-2*total_errors/size == baseline
    actual_cost = read_cost+n*(1-main)
    assert baseline-2*parity <= actual_cost <= baseline+2*n*(1-main)
    return len(spins)*size, actual_cost, 1-main


def growing(length, p):
    u, r, denominator, baseline, parity = quantities(length,p)
    mass = cost = Fraction(0)
    signed_deficient = Fraction(0)
    for counts in product(range(length+1),repeat=3):
        number = prod(comb(length,c) for c in counts)
        w = main_weight(length,p,counts,True)
        assert w >= 0
        mass += number*w
        cost += number*w*(3*length-sum(counts))
        if sum(c > 0 for c in counts) <= 1:
            signed_deficient += number*mask_weight(length,u,counts)
    assert signed_deficient == 4*r**3/(1+3*r*r)
    eta = 1-mass
    assert eta == signed_deficient + 24*r**3/denominator
    gap = cost+3*length*eta-baseline
    assert -2*parity <= gap <= 6*length*eta
    assert gap == (6*length*r**4*(1-u*u)/u + 24*r**3*(length*(1-u)+2))/denominator
    return float(-2*parity), float(gap), float(eta)


def cold_mask_control():
    length, p, cutoff, sites = 16, Fraction(1,8), 7, 4
    u, r, denominator, _, _ = quantities(length,p)
    cells = list(product(range(length+1),repeat=3))
    signed_small, retained = {}, {}
    negative = 0
    reserve_scale = 2**(2*sites+1)*r**3/(denominator*comb(length,sites)**2)
    for counts in cells:
        rank_two = sum(c>0 for c in counts)>=2
        signed = mask_weight(length,u,counts) if rank_two else 0
        negative += signed<0
        signed_small[counts] = signed if sum(counts)<=cutoff else 0
        main = signed-signed_small[counts]
        for i,c in enumerate(counts):
            if counts[(i+1)%3]==counts[(i+2)%3]==sites:
                main -= reserve_scale*(1-u)**c*u**(length-c)
        assert main >= 0
        retained[counts] = main

    def word_atoms(masses):
        atoms = {counts: Fraction(w, 1 << sum(counts)) for counts,w in masses.items()}
        for axis in range(3):
            def transformed(counts):
                old = counts[axis]
                return sum(comb(length-old,j-old)*atoms[counts[:axis]+(j,)+counts[axis+1:]]
                           for j in range(old,length+1))
            atoms = {counts: transformed(counts) for counts in cells}
        return atoms

    small, partial = word_atoms(signed_small), word_atoms(retained)
    assert min(small.values()) >= 0
    residual_by_sector = [Fraction(0)]*4
    for counts in cells:
        a,b,c = (j%2 for j in counts)
        sector_id = (a^b)+2*(a^c)
        target = p**sum(counts)*(1-p)**(3*length-sum(counts))
        target /= (1-r*r if sector_id else 1+3*r*r)
        residual = target-partial[counts]
        assert residual >= 0
        residual_by_sector[sector_id] += residual*prod(comb(length,c) for c in counts)
    assert len(set(residual_by_sector))==1
    assert negative==13
    return len(cells), negative


if __name__ == "__main__":
    atoms = 0
    for p in (Fraction(1,8), Fraction(1,4), Fraction(1,3)):
        checked, cost, fully_read = all_signings(2,p)
        atoms += checked
        if p == Fraction(1,4):
            _, _, _, baseline, parity = quantities(2,p)
            print(f"Six edges, p=1/4: parity {parity}, baseline {baseline}, "
                  f"certified reads {baseline-2*parity}, simple sampler {cost}.")
    for length,p in ((2,Fraction(1,3)), (3,Fraction(3,8))):
        checked, _, _ = all_signings(length,p,True)
        atoms += checked
    columns = sum(verify_dual(n) for n in (6,9,12,24,48))
    print(f"Verified {atoms:,} spin probabilities over all raw signings and {columns:,} dual columns.")
    for length in (4,8,16):
        lower, gap, fully_read = growing(length,Fraction(1,4))
        print(f"Length {length}: certified excess {lower:.8g}, constructed excess {gap:.8g}, "
              f"all-read probability {fully_read:.8g}.")
    layers, negatives = cold_mask_control()
    print(f"Cold control repaired {negatives} negative rank-two count triples and "
          f"verified all {layers:,} joint error layers on 48 edges.")
