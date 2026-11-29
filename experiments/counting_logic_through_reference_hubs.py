"""The degree-four reference-hub statistic on the actual anonymous robust print."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt

from affine_product_side_search import solve_rows
from recover_old_clauses_from_robust_reprints import decode_scopes, energy_interval, recover_parity_scopes
from robust_matching_repairs_on_four_row_lifts import clause_gate_blocks
from word_maps_for_anonymous_robust_reprints import actual_hubs


def four_corners(sites, charge):
    """Descending forbidden-corner integer, with bit j denoting a negative literal."""
    return [tuple(-v if (c>>j)&1 else v for j,v in enumerate(sites))
            for c in range(7,-1,-1) if c.bit_count()%2 != charge]


def expand_base(base, align_addresses=False):
    """Atserias–Dawar's doubled variables, eight XORs per row, four ordinary clauses per XOR."""
    clauses = []
    for sites, rhs in base:
        if rhs not in (0,1) or min(sites)<1 or len(set(sites))!=3:
            raise ValueError("expected a proper numbered ternary parity equation")
        for slot in range(8):
            address = slot ^ (rhs if align_addresses else 0)
            lifted = [2*(v-1)+1+((address>>j)&1) for j,v in enumerate(sites)]
            clauses.extend(four_corners(lifted,rhs^(address.bit_count()%2)))
    return clauses


def reference_marks(clauses):
    flags = []
    for program in clause_gate_blocks(clauses):
        for x,y,z,_ in program:
            flags.extend(x==y for w in (0,x,0,y,z,z) if w==0)
    return flags


def reference_side(equations):
    return isqrt(288*equations-1)+1


def minimum_hub_positions(side):
    if side < 5:
        raise ValueError("the degree-four test requires side at least five")
    def degree(t):
        return len({v%side for v in (2*t,-2*t,2*t+1,-2*t-1)}-{0})
    exceptional = [i for i in range(side) if degree(i)==2]
    return [x*side+y for x in exceptional for y in exceptional]


def literal_template_scores(charges, align_addresses=False):
    """Price the full losing/gaining positions using just the two literal templates."""
    sides = [reference_marks(four_corners((1,2,3),b)) for b in (0,1)]
    positions = minimum_hub_positions(reference_side(len(charges)))
    marks = []
    for pos in positions:
        row, offset = divmod(pos,288)
        if row >= len(charges):
            continue
        slot, local = divmod(offset,36)
        rhs = charges[row]
        address = slot ^ (rhs if align_addresses else 0)
        marks.append(sides[rhs^(address.bit_count()%2)][local])
    return len(positions), len(marks), sum(marks)


def received_probe(scopes, printed_rows, rows_per_block):
    """Compute the pair-color statistic using only recovered raw relations."""
    source, geo = decode_scopes(scopes,printed_rows,rows_per_block,retain_geometry=True)
    ref = {v:n for v,n in geo.clean_neighbors.items() if geo.wire_at[v]==geo.reference}
    eligible = occupied = marked = 0
    for pairs in actual_hubs(ref):
        sites = [v for pair in pairs for v in pair]
        if sum(len(ref[v])==96 for v in sites)!=8:
            continue
        eligible += 1
        modules = {geo.module_at[v] for v in sites if len(ref[v])==64}
        if not modules:
            continue
        if len(modules)!=1:
            raise ValueError("a reference hub must carry at most one gate attachment")
        occupied += 1
        x,y,_ = geo.gates[geo.gate_at[modules.pop()]]
        marked += x==y
    return source, (eligible,occupied,marked)


def probe_native(clauses):
    return received_probe(*recover_parity_scopes(clauses))


def _recognized_xor_word(clauses, randbits):
    clauses = tuple(clauses)
    groups = defaultdict(Counter)
    names = sorted({abs(x) for c in clauses for x in c})
    ids = {v:i for i,v in enumerate(names)}
    for c in clauses:
        ordered = sorted(c,key=abs)
        key = tuple(abs(x) for x in ordered)
        if len(key)!=3 or len(set(key))!=3:
            raise ValueError("expected a proper ordinary clause")
        groups[key][sum(int(x<0)<<i for i,x in enumerate(ordered))] += 1
    equations = []
    for sites, amounts in groups.items():
        mask = sum(1<<ids[v] for v in sites)
        for parity in (0,1):
            copies = {amounts[c] for c in range(8) if c.bit_count()%2==parity}
            if len(copies)!=1:
                raise ValueError("source is outside the complete four-corner family")
            if copies.pop():
                equations.append((mask,1^parity))
    solution = solve_rows(equations,len(names))
    if solution is None:
        return None
    bits, basis = solution
    if randbits is not None:
        directions = [row for row in basis if row]
        if directions:
            seed = randbits(len(directions))
            if not 0 <= seed < 1 << len(directions):
                raise ValueError("randbits returned a value outside the requested bit width")
            for j, row in enumerate(directions):
                if seed >> j & 1:
                    bits ^= row
    old = {v:(bits>>i)&1 for i,v in enumerate(names)}
    if not all(any(old[abs(x)]^(x<0) for x in c) for c in clauses):
        raise ArithmeticError("the eliminated word failed an original clause")
    return old


def old_xor_word(clauses):
    """Recognize complete parity-corner packets with multiplicity and find a verified perfect word."""
    return _recognized_xor_word(clauses, None)


def uniform_old_xor_word(clauses, randbits):
    """Sample a verified perfect word using one fair bit per free coordinate.

    Contradictory complete banks return None. Incomplete banks raise ValueError.
    The sampler requests no random bits in either case or for a unique solution.
    """
    if not callable(randbits):
        raise TypeError("randbits must supply the requested number of independent fair bits")
    return _recognized_xor_word(clauses, randbits)


def xor_energy_on_promise(source, epsilon=Fraction(1,128)):
    """For a perfect source or old loss at least (1/8-epsilon)m in the complete XOR family."""
    if not 0 <= epsilon <= Fraction(1,128):
        raise ValueError("this accuracy certificate uses epsilon at most 1/128")
    word = old_xor_word(source.clauses)
    m = len(source.clauses)
    bound = (Fraction(1,8)-epsilon)*m
    lower, upper = (0,0) if word is not None else (-(-bound.numerator//bound.denominator),m//8)
    if lower>upper:
        raise ValueError("the stipulated loss promise has an empty NO interval at this size")
    lo,hi = energy_interval(source,lower,upper)
    return lo,hi,word
