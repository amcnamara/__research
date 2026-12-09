"""Reprice the earlier aligned first-word law on the changed file with signed partner completion."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

from finite_packing_of_shared_bank_sat_words import budget
from received_shared_sites_on_three_parallel_sat_cells import complete_shell_law,mask,weighted_choice
from shared_first_sites_on_three_parallel_sat_cells import conditional_shells,solve_packing
from synchronizing_finite_shared_bank_sat_words import registered_packing


@cache
def conditional_sum_probability(kernels,limit):
    counts = {0:1}
    denom = 1
    for kernel in kernels:
        next_counts = Counter()
        for total,w in counts.items():
            for z,v in kernel:
                if total+z <= limit:
                    next_counts[total+z] += w*v
        counts = next_counts
        denom *= sum(v for _,v in kernel)
    return Fraction(sum(counts.values()),denom)


def independent_probability(read):
    total = Fraction()
    for key,m in read.common_counts.items():
        kernels = tuple(tuple((z,w) for z,w in enumerate(row) if w)
                        for row,n in zip(read.counts(key),read.sizes,strict=True) for _ in range(n))
        total += Fraction(m,1<<15)*conditional_sum_probability(kernels,budget(len(read.cells)))
    return total


@cache
def aligned_law(a,base_parity,cells):
    row = conditional_shells(15,0,a,0,base_parity)
    packing = solve_packing(row) if cells==3 else registered_packing(row,cells)
    return complete_shell_law(row,cells,packing)


@cache
def private_sizes(a,z,p):
    return {j:comb(15,j) for j in range(16) if min(a,j)==z and (a+j)%2==p}


@cache
def translated_kernel(a,z,p,actual_a,flip):
    tally = Counter()
    for j,w in private_sizes(a,z,p).items():
        if flip:
            if j:
                tally[min(actual_a,j-1)] += j*w
            if j<15:
                tally[min(actual_a,j+1)] += (15-j)*w
        else:
            tally[min(actual_a,j)] += 15*w
    return tuple(sorted(tally.items()))


def transported_probability(read,base_parity):
    if len(read.types)!=2 or read.types[0][0]!=0:
        raise ValueError("the comparison uses two observed types, one in the reference section")
    n = len(read.cells)
    base,other = read.types
    size = read.sizes[1]
    splits = tuple(combinations(range(n),size))
    total = Fraction()
    for (a,b),multiplicity in read.common_counts.items():
        mass = Fraction()
        for t,w in aligned_law(a,base_parity,n).items():
            assignments = Counter()
            for selected in splits:
                chosen = set(selected)
                first = tuple(t[i] for i in range(n) if i not in chosen)
                second = tuple(t[i] for i in selected)
                assignments[first,second] += 1
            for (first,second),occurs in assignments.items():
                kernels = tuple(translated_kernel(a,z,base_parity,actual_a,(delta.bit_count()+p+base_parity)%2)
                                for pattern,(delta,p),actual_a in ((first,base,a),(second,other,b)) for z in pattern)
                mass += w*Fraction(occurs,len(splits))*conditional_sum_probability(kernels,budget(n))
        total += Fraction(multiplicity,2**29)*mass
    return total


def draw_transported(read,base_parity,rng):
    shared = rng.randrange(1<<15)
    a = shared.bit_count()
    common_word = read.reference ^ mask(i for j,i in enumerate(read.common) if shared>>j&1)
    n = len(read.cells)
    pattern = list(weighted_choice(aligned_law(a,base_parity,n),rng))
    rng.shuffle(pattern)
    out = read.incoming & read.pins
    price = 0
    for cell,p,z in zip(read.cells,read.parities,pattern,strict=True):
        real_bad = (common_word^cell.section)&read.shared_mask
        delta = (read.reference^cell.section)&read.shared_mask
        private = sorted(i for i,_,_ in cell.bijection if not (read.shared_mask>>i&1))
        j = weighted_choice(private_sizes(a,z,base_parity),rng)
        private_bad = mask(rng.sample(private,j))
        if (delta.bit_count()+p+base_parity)%2:
            private_bad ^= 1<<private[0]
        left = cell.section ^ real_bad ^ private_bad
        assert (real_bad.bit_count()+private_bad.bit_count())%2==p and (left&read.shared_mask)==common_word
        right = sum(((left>>i&1)^flip)<<k for i,k,flip in cell.bijection)
        out |= left|right
        price += 5*min(real_bad.bit_count(),private_bad.bit_count())
    loss,word = read.native.complete(out)
    if loss != price:
        raise ArithmeticError("the transported first word violated its actual optimized price")
    return loss,word
