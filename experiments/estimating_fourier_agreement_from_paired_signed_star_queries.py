"""Two-point estimators for moments of the actual named binary check agreement."""

from math import ceil, log

def sample_shift(checks, order, rng):
    if order < 0 or not checks:
        raise ValueError("a nonempty check list and nonnegative moment order are required")
    shift = 0
    phase = 1
    for _ in range(order):
        row,target = rng.choice(checks)
        if rng.getrandbits(1):
            shift ^= row
            phase *= -1 if target else 1
    return shift,phase


def flat_moment_trial(checks,order,sample_syndrome,read_sign,rng):
    shift,phase = sample_shift(checks,order,rng)
    first = sample_syndrome(rng)
    return phase*read_sign(first)*read_sign(first^shift)


def weighted_moment_trial(checks,order,sample_mass,visibility,rng):
    shift,phase = sample_shift(checks,order,rng)
    first = sample_mass(rng)
    if rng.getrandbits(1):
        first ^= shift
    return phase*visibility(first,first^shift)


def moment_order(yes_fraction,no_fraction,passing_mass):
    """Return the least order giving a factor four margin on rational inputs."""
    if not 0 < no_fraction < yes_fraction <= 1 or not 0 < passing_mass <= 1:
        raise ValueError("a positive decision gap and passing mass are required")
    ratio = yes_fraction/no_fraction
    order = 0
    margin = passing_mass
    while margin < 4:
        margin *= ratio
        order += 1
    return order


def combine(basis,indices):
    value = 0
    while indices:
        bit = indices & -indices
        value ^= basis[bit.bit_length()-1]
        indices ^= bit
    return value


def heavy_cosets(annihilator,mass_floor,failure,paired_response,rng):
    """List restricted characters with Fourier mass at least mass_floor."""
    if not 0 < mass_floor <= 1 or not 0 < failure < 1:
        raise ValueError("a positive mass floor and a failure probability are required")
    width = len(annihilator)
    cap = ceil(2/mass_floor)
    trials = ceil(32*log(4*max(1,width)*cap/failure)/mass_floor**2)
    prefixes = [0]
    for j in range(width):
        children = prefixes+[p|(1<<j) for p in prefixes]
        totals = dict.fromkeys(children,0)
        for _ in range(trials):
            coins = rng.getrandbits(j+1)
            report = paired_response(combine(annihilator,coins),rng)
            for p in children:
                totals[p] += -report if (coins&p).bit_count()%2 else report
        prefixes = [p for p in children if totals[p] >= trials*3*mass_floor/4]
        if len(prefixes)>cap or not prefixes:
            return []
    return prefixes


def favorable_coset_word(center,directions):
    """Fix a uniform affine coset one bit at a time to preserve its mean weight."""
    unresolved = [0]*(len(directions)+1)
    for i in reversed(range(len(directions))):
        unresolved[i] = unresolved[i+1] | directions[i]
    word = center
    for i,direction in enumerate(directions):
        fixed = ~unresolved[i+1]
        alternate = word^direction
        if (alternate&fixed).bit_count() > (word&fixed).bit_count():
            word = alternate
    return word
