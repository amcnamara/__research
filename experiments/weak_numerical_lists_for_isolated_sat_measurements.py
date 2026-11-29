"""Recover a verified old word from weak numerical predictions on original Gibbs prints."""

from fractions import Fraction as F
from itertools import product
from math import ceil

from pinned_gate_sign_cnf import zero_pad_rows
from reprinting_ordinary_loss_at_binary_rank import proper_rows
from semilinear_shift_grouping import xor_clauses
from three_gibbs_levels_on_adjacent_sat_restrictions import combine_gap_sources


def digits(value, width):
    if not 0 <= value < 3**width:
        raise ValueError("value outside the ternary address space")
    out = []
    for _ in range(width):
        value, digit = divmod(value, 3)
        out.append(digit)
    return tuple(out)


def index(word):
    value = 0
    for digit in reversed(word):
        if digit not in (0, 1, 2):
            raise ValueError("invalid ternary digit")
        value = 3*value + digit
    return value


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True)) % 3


def isolated_formula(clauses, variables, masks, targets):
    """Proper CNF for a binary affine restriction on the original named variables."""
    original, _ = proper_rows(clauses, variables)
    pads = tuple(range(variables+1, variables+4))
    rows = list(original) + zero_pad_rows(pads)
    fresh = pads[-1] + 1
    for mask, target in zip(masks, targets, strict=True):
        if not 0 <= mask < 1 << variables or target not in (0, 1):
            raise ValueError("invalid binary observation")
        current = pads[2]
        for j in range(variables):
            if mask >> j & 1:
                rows.extend(sorted(xor_clauses((current, j+1, fresh), 0)))
                current = fresh
                fresh += 1
        rows.append((current if target else -current, pads[0], pads[1]))
    return tuple(rows)


def residue_predicates(clauses, coefficients, offset, *, sites=None):
    """Return proper broad and narrow formulas for residues {0,1} and {0}."""
    original, largest = proper_rows(clauses, None)
    if offset not in (0,1,2) or any(v not in (0,1,2) for v in coefficients):
        raise ValueError("invalid ternary measurement")
    sites = tuple(range(1,len(coefficients)+1)) if sites is None else tuple(sites)
    if len(sites)!=len(coefficients) or len(set(sites))!=len(sites) or any(type(v) is not int or v<1 for v in sites):
        raise ValueError("expected distinct positive checksum sites")
    first = max(largest, max(sites,default=0)) + 1
    pads = tuple(range(first, first+3))
    rows = list(original) + zero_pad_rows(pads)
    state = tuple(range(first+3, first+6))
    rows.append((state[offset], pads[0], pads[1]))
    for i in range(len(coefficients)+1):
        a, b, c = state
        rows.extend(((-a,-b,pads[0]), (-a,-c,pads[0]), (-b,-c,pads[0])))
        if i == len(coefficients):
            break
        following = tuple(x+3 for x in state)
        for j, present in enumerate(state):
            rows.append((-present, sites[i], following[j]))
            rows.append((-present, -sites[i], following[(j+coefficients[i]) % 3]))
        state = following
    return (tuple(rows + [(-state[2], pads[0], pads[1])]),
            tuple(rows + [(state[0], pads[0], pads[1])]))


def residue_print(clauses, coefficients, offset, gap_compiler):
    broad, narrow = residue_predicates(clauses, coefficients, offset)
    return combine_gap_sources(gap_compiler(broad), gap_compiler(narrow))


def prefix_disjunction(clauses, variables, prefixes):
    """Ordinary proper SAT with an existential choice of one allowed prefix."""
    original, _ = proper_rows(clauses,variables)
    pads = tuple(range(variables+1,variables+4))
    rows = list(original) + zero_pad_rows(pads)
    selectors = list(range(pads[-1]+1,pads[-1]+1+len(prefixes)))
    for sel,prefix in zip(selectors,prefixes):
        for site,bit in enumerate(prefix,1):
            rows.append((-sel,site if bit else -site,pads[0]))
    fresh = pads[-1]+1+len(selectors)
    if len(selectors) <= 3:
        rows.append(tuple(selectors) + pads[:3-len(selectors)])
    else:
        rows.append((selectors[0],selectors[1],fresh))
        for v in selectors[2:-2]:
            rows.append((-fresh,v,fresh+1))
            fresh += 1
        rows.append((-fresh,selectors[-2],selectors[-1]))
    return tuple(rows)


def verified_by_prefix_lists(clauses, variables, width, gap_compiler, estimate, decorated, samples=1,
                             record=None):
    """Polynomial when 3^width is polynomial. A deterministic truthful short list needs one call."""
    if width < 1 or samples < 1:
        raise ValueError("positive address width and sample count required")
    size = 3**width
    addresses = [digits(j,width) for j in range(size)]
    prefixes = [()]
    for _ in range(variables):
        prefixes = [p+(b,) for p in prefixes for b in (0,1)]
        while len(prefixes) >= size:
            pool = prefixes[:size]
            layouts = []
            for i in range(width):
                pair = [prefix_disjunction(clauses,variables,[p for p,j in zip(pool,addresses) if j[i] <= limit])
                        for limit in (1,0)]
                layouts.append(combine_gap_sources(*(gap_compiler(f) for f in pair)))
            records = tuple((record or printed_record)(w,decorated) for w in layouts)
            votes = [0]*size
            for trial in range(samples):
                included = {index(tuple(w.symbol(x,decorated) for w,x in zip(layouts,v,strict=True)))
                            for v in estimate(records)}
                for j in included:
                    votes[j] += 1
            del prefixes[min(range(size),key=votes.__getitem__)]
    return next((w for w in prefixes if all(any(w[abs(v)-1] == (v>0) for v in row) for row in clauses)),None)


def printed_record(layout, decorated):
    """Supply the length and signed-row reader for the complete canonical CNF."""
    native = layout.printing(decorated)
    return native.rows, native.row


def conditional_matrix(target, multiplier, rng):
    """Uniform R conditional on aR=target for a fixed nonzero multiplier a."""
    pivot = next((i for i,a in enumerate(multiplier) if a % 3), None)
    if pivot is None:
        raise ValueError("a nonzero multiplier is required")
    rows = [() if i == pivot else tuple(rng.randrange(3) for _ in target)
            for i in range(len(multiplier))]
    inverse = multiplier[pivot] % 3  # both nonzero residues are self-inverse
    rows[pivot] = tuple(inverse*(t - sum(multiplier[i]*row[j] for i,row in enumerate(rows) if i != pivot)) % 3
                        for j,t in enumerate(target))
    return tuple(rows)


def scalar_measurement(target, width, limit, make_print, estimate, decorated, rng, record=printed_record):
    """One classical oracle call on a batch of complete prints. Return one ternary character value."""
    multiplier = digits(rng.randrange(1,3**width),width)
    matrix = conditional_matrix(target,multiplier,rng)
    offsets = tuple(rng.randrange(3) for _ in matrix)
    layouts = tuple(make_print(row,b) for row,b in zip(matrix,offsets))
    observed = tuple(estimate(tuple(record(w,decorated) for w in layouts)))
    if len(observed) > limit:
        raise ValueError("the numerical list exceeds its declared size")
    j = rng.randrange(limit)
    point = (0,)*width
    if j < len(observed):
        point = tuple(w.symbol(x,decorated) for w,x in zip(layouts,observed[j],strict=True))
    return (dot(multiplier,point) - dot(multiplier,offsets)) % 3


def prefix_power(prefix, length, evaluate, rng, samples):
    """Unbiased real estimate of the Fourier mass above this prefix, including noisy replies."""
    score = 0
    for _ in range(samples):
        x = tuple(rng.randrange(3) for _ in prefix)
        other = tuple(rng.randrange(3) for _ in prefix)
        tail = tuple(rng.randrange(3) for _ in range(length-len(prefix)))
        phase = evaluate(x+tail) - evaluate(other+tail) - dot(prefix,x) + dot(prefix,other)
        score += 2 if phase % 3 == 0 else -1
    return F(score, 2*samples)


def fourier_word(variables, evaluate, alpha, verify, rng, failure=F(1,6)):
    """Search only Boolean frequency names and verify every word surviving the prefix test."""
    if variables < 1 or not 0 < alpha <= 1 or not 0 < failure < 1:
        raise ValueError("invalid dimension, correlation or failure bound")
    alpha = F(alpha)
    capacity = ceil(2/alpha**2)
    nodes = 2*variables*capacity
    samples = ceil(18*ceil(2*nodes/failure).bit_length()/alpha**4)
    prefixes = [()]
    for _ in range(variables):
        kept = []
        for prefix, bit in product(prefixes,(0,1)):
            child = prefix + (bit,)
            if prefix_power(child,variables,evaluate,rng,samples) >= 3*alpha**2/4:
                kept.append(child)
                if len(kept) > capacity:
                    return None
        if not kept:
            return None
        prefixes = kept
    return next((w for w in prefixes if verify(w)),None)


def verified_from_weak_lists(clauses, variables, width, limit, advantage, gap_compiler, estimate,
                             decorated, rng, attempts=None, record=printed_record):
    """Randomized SAT search with one explicit physical batch per scalar observation."""
    rows, _ = proper_rows(clauses,variables)
    if variables < 1 or width < 1 or not 1 <= limit < 3**width or not 0 < advantage <= 1:
        raise ValueError("invalid weak-list parameters")
    verify = lambda w: all(any(w[abs(v)-1] == (v>0) for v in row) for row in rows)
    trials = 16*(variables+1) if attempts is None else attempts
    for _ in range(trials):
        count = rng.randrange(1,variables+2)
        isolated = isolated_formula(rows,variables,[rng.getrandbits(variables) for _ in range(count)],
                                    [rng.randrange(2) for _ in range(count)])
        def make_print(coefficients, offset):
            return residue_print(isolated,coefficients,offset,gap_compiler)
        def evaluate(t):
            return scalar_measurement(t,width,limit,make_print,estimate,decorated,rng,record)
        word = fourier_word(variables,evaluate,F(advantage)/limit,verify,rng)
        if word is not None:
            return word
    return None


def blind_list(menus, limit, rng):
    """Uniform distinct ternary addresses, including when 3^k exceeds a machine integer."""
    size = 3**len(menus)
    if not 1 <= limit <= size or any(len(m)!=3 for m in menus):
        raise ValueError("expected ternary menus and a feasible list size")
    selected = set()
    for j in range(size-limit,size):
        pick = rng.randrange(j+1)
        selected.add(j if pick in selected else pick)
    return tuple(tuple(m[i] for m,i in zip(menus,digits(v,len(menus)))) for v in sorted(selected))


def threshold_formula(questions, bound):
    """Ordinary SAT for I >= bound, I having one digit per pair of nested SAT questions."""
    width = len(questions)
    if bound <= 0:
        return ()
    if bound >= 3**width:
        return ((),)
    target = digits(bound,width)
    rows = []
    enables = []
    fresh = 1
    # The easier question enables digit 1, the harder enables digit 2.
    for harder,easier in questions:
        flags = []
        for formula in (easier,harder):
            flag = fresh
            fresh += 1
            names = sorted({abs(a) for clause in formula for a in clause})
            number = {name:fresh+j for j,name in enumerate(names)}
            fresh += len(names)
            for clause in formula:
                rows.append((-flag,*(number[abs(a)] if a>0 else -number[abs(a)] for a in clause)))
            flags.append(flag)
        enables.append(tuple(flags))
        rows.append((-flags[1],flags[0]))
    # One selected position certifies strict improvement there, or equality at all positions.
    cases = []
    for i in range(-1,width):
        if i >= 0 and target[i] == 2:
            continue
        case = fresh
        fresh += 1
        cases.append(case)
        for j in range(i+1,width):
            if target[j]:
                rows.append((-case,enables[j][target[j]-1]))
        if i >= 0:
            rows.append((-case,enables[i][target[i]]))
    rows.append(tuple(cases))
    return tuple(rows)


def adaptive_estimates(menus, questions, decide, candidates=None):
    """Use binary search on the sorted candidate addresses; return the corresponding complete vector."""
    size = 3**len(menus)
    values = range(size) if candidates is None else tuple(candidates)
    if candidates is not None and (not values or any(not 0 <= x < size for x in values)
                                   or any(a >= b for a,b in zip(values,values[1:]))):
        raise ValueError("expected a nonempty increasing list of addresses")
    chosen = _last_true(size if candidates is None else len(values), values.__getitem__, questions, decide)
    return tuple(m[2-i] for m,i in zip(menus,digits(values[chosen],len(menus)),strict=True))


def _last_true(length, address, questions, decide):
    lo,hi = 0,length-1
    while lo < hi:
        middle = (lo+hi+1)//2
        if decide(threshold_formula(questions,address(middle))):
            lo = middle
        else:
            hi = middle-1
    return lo


def budgeted_list(menus, questions, decide, budget, limit, rng):
    """One random circular interval, searched as sorted bins by at most budget actual SAT calls."""
    if budget < 0 or limit < 1:
        raise ValueError("nonnegative query budget and positive list size required")
    size = 3**len(menus)
    covered = min(size, limit << min(budget,size.bit_length()))
    first = 0 if covered == size else rng.randrange(size)
    wrap = max(0,first+covered-size)
    def address(j):
        return j if j < wrap else first+j-wrap
    bins = (covered+limit-1)//limit
    selected = _last_true(bins,lambda j:address(j*limit),questions,decide)
    return tuple(tuple(m[2-i] for m,i in zip(menus,digits(address(j),len(menus)),strict=True))
                 for j in range(limit*selected,min(covered,limit*(selected+1))))


def weak_single_address(size, witness_bits, accepts, rng):
    """Bounded fair-bit guess with an exponentially small uniform advantage. accepts(j,z) verifies I>=j."""
    if size < 2 or witness_bits < 0:
        raise ValueError("invalid address count or witness length")
    small = (4*size-1).bit_length()
    depth = witness_bits + small + 3
    scale = 1 << depth
    draw = rng.getrandbits(depth)
    address = ((draw+1)*size-1)//scale
    position = draw - address*scale//size
    if address == size-1:
        return 0 if position < 4 else address
    if position < scale >> small and accepts(address+1,rng.getrandbits(witness_bits)):
        return address+1
    return address


def bounded_fair_estimate(menus, questions, rng):
    """One numerical vector with strictly positive, potentially exponential advantage."""
    k = len(menus)
    count = sum(len({abs(v) for c in formula for v in c}) for pair in questions for formula in pair)
    width = count + 3*k + 1
    def accepts(bound, word):
        return all(any((word >> (abs(v)-1) & 1) == (v>0) for v in row)
                   for row in threshold_formula(questions,bound))
    guess = weak_single_address(3**k,width,accepts,rng)
    return tuple(m[2-j] for m,j in zip(menus,digits(guess,k),strict=True))
