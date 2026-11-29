"""Extract one Boolean witness from equality of two independently measured recoded replies."""

from fractions import Fraction as F
from math import ceil

from affine_selector_fourier_groups import affine_space
from mask_only_estimates_for_sparse_physical_checks import pack_mask, tag_rows
from weak_numerical_lists_for_isolated_sat_measurements import isolated_formula, residue_predicates
from three_gibbs_levels_on_adjacent_sat_restrictions import combine_gap_sources


def recoded_predicates(clauses, variables, matrix, signs, offset):
    """Each packed row defines one binary affine measurement. The final sum uses only those outputs."""
    clauses = tuple(tuple(row) for row in clauses)
    if variables < 1 or len(matrix) != len(signs) or not matrix:
        raise ValueError("positive variable count and one sign per affine row required")
    if any(type(r) is not int or not 0 <= r < 1 << (variables+1) for r in matrix):
        raise ValueError("invalid binary affine rows")
    if any(a not in (1,2) for a in signs):
        raise ValueError("expected a nonzero ternary sign at every measured binary output")
    largest = max(variables, max((abs(v) for c in clauses for v in c), default=0))
    sites = tuple(range(largest+1,largest+len(matrix)+1))
    old_mask = (1<<variables)-1
    masks = [(r & old_mask) | (1<<(site-1)) for site,r in zip(sites,matrix)]
    rhs = [r>>variables for r in matrix]
    measured = isolated_formula(clauses,sites[-1],masks,rhs)
    return residue_predicates(measured,signs,offset,sites=sites)


def physical_report(clauses, variables, gap_compiler, estimate, decorated):
    """The estimator sees a signed clause count and reader. The writer decodes its numerical reply."""
    clauses = tuple(tuple(row) for row in clauses)
    def report(matrix, signs, offset):
        pair = recoded_predicates(clauses,variables,matrix,signs,offset)
        layout = combine_gap_sources(*(gap_compiler(rows) for rows in pair))
        received = tag_rows(layout.printing(decorated),pack_mask(signs,offset))
        return layout.symbol(estimate(received),decorated)
    return report


def collision_sample(test, variables, width, report, rng):
    """A fresh pair of labels with a shared public sign vector and common offset."""
    matrix = tuple(rng.getrandbits(variables+1) for _ in range(width))
    subset = rng.getrandbits(width)
    shifted = tuple(x^test if subset>>i&1 else x for i,x in enumerate(matrix))
    signs = tuple(1+rng.randrange(2) for _ in matrix)
    offset = rng.randrange(3)
    return int(report(matrix,signs,offset) == report(shifted,signs,offset))


def collision_word(variables, collision, gamma, verify, rng, failure=F(1,6)):
    """For a positive Fourier spectrum, estimate prefix mass by one restricted character average."""
    if variables<1 or not 0<gamma<=1 or not 0<failure<1:
        raise ValueError("invalid size or mass guarantee")
    gamma = F(gamma)
    capacity = ceil(2/gamma)
    samples = ceil(32*ceil(4*variables*capacity/failure).bit_length()/gamma**2)
    prefixes = [0]
    for j in range(variables):
        kept = []
        for head in prefixes:
            scores = [0,0]
            for _ in range(samples):
                t = rng.getrandbits(j+1)
                value = collision(t)
                base = -value if (t&head).bit_count()%2 else value
                scores[0] += base
                scores[1] += -base if t>>j&1 else base
            for bit,score in enumerate(scores):
                if F(score,samples)>=3*gamma/4:
                    kept.append(head | (bit<<j))
            if len(kept)>capacity:
                return None
        if not kept:
            return None
        prefixes = kept
    for v in prefixes:
        word = tuple(v>>j&1 for j in range(variables))
        if verify(word):
            return word
    return None


def difference_word(variables, declares_difference, advantage, verify, rng):
    """A joint binary comparison beats always declaring equality by the supplied advantage."""
    if not 0 < advantage <= 1:
        raise ValueError("a positive comparison advantage is required")
    def autocorrelation(test):
        first = rng.getrandbits(variables+1)
        return int(declares_difference(first)) * int(declares_difference(first ^ test))
    return collision_word(variables,autocorrelation,F(advantage)**2,verify,rng)


def word_from_certified_differences(variables, certifies_difference, density, verify, rng):
    """All tests use independent random rows. A positive certificate supplies one exact equation."""
    if variables < 1 or not 0 < density <= 1:
        raise ValueError("positive size and certificate density required")
    columns = variables+1
    equations = [(1 << variables, 1)]
    for _ in range(ceil(12*columns/F(density))):
        test = rng.getrandbits(columns)
        if certifies_difference(test):
            equations.append((test, 1))
    solution = affine_space(columns,equations)
    if solution is None:
        return None
    dimension, forms = solution
    if (1 << dimension) > 2/F(density):
        return None
    for point in range(1 << dimension):
        affine_point = 1 | (point << 1)
        word = tuple((f & affine_point).bit_count() % 2 for f in forms[:variables])
        if verify(word):
            return word
    return None


def verified_from_recoded_reports(clauses, variables, width, advantage, gap_compiler, estimate,
                                  decorated, rng, attempts=None):
    if width<1 or variables<1 or not 0<advantage<=1:
        raise ValueError("invalid recoded estimator parameters")
    rows = tuple(tuple(c) for c in clauses)
    verify = lambda w: all(any(w[abs(v)-1]==(v>0) for v in c) for c in rows)
    for _ in range(16*(variables+1) if attempts is None else attempts):
        t = rng.randrange(1,variables+2)
        old = isolated_formula(rows,variables,[rng.getrandbits(variables) for _ in range(t)],
                               [rng.randrange(2) for _ in range(t)])
        report = physical_report(old,variables,gap_compiler,estimate,decorated)
        def collision(v):
            return collision_sample(v,variables,width,report,rng)
        word = collision_word(variables,collision,F(advantage)**2/2,verify,rng)
        if word is not None:
            return word
    return None
