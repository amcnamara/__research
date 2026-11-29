"""Return an old word and its scored physical completion using protected true literals."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations
from fractions import Fraction
from random import SystemRandom

from gaussian_witnesses_on_signed_ordinary_triples import loss
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


@dataclass
class Witness:
    raw: dict
    failures: int
    trials: int


def source_rows(rows):
    rows = tuple(tuple(row) for row in rows)
    if not rows or any(len(r) != 3 or not all(r) or len(set(map(abs, r))) != 3 for r in rows):
        raise ValueError("expected a nonempty list of ordinary proper triples")
    return rows


def protect_and_flip(rows, initial, ranks):
    held = set()
    for row in rows:
        true = (abs(lit) for lit in row if initial[abs(lit)] == (lit > 0))
        owner = max(true, key=lambda v: (ranks[v], v), default=None)
        if owner is not None:
            held.add(owner)
    return {v: bit if v in held else 1-bit for v, bit in initial.items()}


def passing_word(rows, rng=None, attempts=1024):
    rows = source_rows(rows)
    if not isinstance(attempts, int) or attempts < 1:
        raise ValueError("at least one trial is needed")
    rng = SystemRandom() if rng is None else rng
    sites = sorted({abs(lit) for row in rows for lit in row})
    best = None
    for trial in range(1, attempts+1):
        initial = {v: rng.getrandbits(1) for v in sites}
        ranks = {v: rng.getrandbits(32) for v in sites}
        raw = protect_and_flip(rows, initial, ranks)
        failures = loss(rows, raw)
        if best is None or failures < best.failures:
            best = Witness(raw, failures, trial)
        if 32 * failures < 3 * len(rows):
            return best
    return Witness(best.raw, best.failures, attempts)


def printed_word(printed, rng=None, attempts=1024):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    witness = passing_word(rows, rng, attempts)
    word = _physical_word(printed, rows, decorated, mapping, witness.raw, witness.failures)
    return word, witness


def signed_kernel_word(rows):
    """Find a perfect NAE word when the signed incidence kernel has full coordinate support."""
    from reading_interior_minority_modes_of_native_clauses import nullspace_rows
    rows = source_rows(rows)
    sites = sorted({abs(lit) for row in rows for lit in row})
    index = {v:i for i,v in enumerate(sites)}
    gram = [[0]*len(sites) for _ in sites]
    for row in rows:
        for u in row:
            for v in row:
                gram[index[abs(u)]][index[abs(v)]] += 1 if (u>0)==(v>0) else -1
    basis = nullspace_rows(gram)
    if any(not any(coordinate) for coordinate in basis):
        return None
    vector = [0]*len(sites)
    for column in zip(*basis):
        forbidden = {-v//c for v,c in zip(vector,column) if v and c and v%c==0}
        scale = next(k for k in range(1,len(sites)+2) if k not in forbidden)
        vector = [v+scale*c for v,c in zip(vector,column)]
    raw = {v:int(z>0) for v,z in zip(sites,vector)}
    if not all(vector) or loss(rows,raw) or loss(rows,{v:1-x for v,x in raw.items()}):
        raise ArithmeticError("signed kernel did not give a two-coloring of every row")
    return raw


def clause_neighborhoods(rows):
    """For a false literal only its opposite occurrences can freeze its site."""
    by_literal = {}
    for row in rows:
        for index, lit in enumerate(row):
            by_literal.setdefault(lit, []).append(tuple(row[j] for j in range(3) if j != index))
    return [tuple(tuple(by_literal.get(-lit, ())) for lit in row) for row in rows]


def selected_row_probability(selected, fixed, prefix):
    """Price all selected protections by integrating over at most two root priorities."""
    comparisons = {}
    for root, pair in selected:
        for literal in pair:
            comparisons.setdefault(abs(literal), [set(),set()])[literal > 0].add(root)
    future = {r for r,_ in selected if r not in prefix}
    probability = Fraction(0)
    for order in permutations(future):
        positions = {r:i for i,r in enumerate(order)}
        polynomial = {tuple(0 for _ in order): 1}
        denominator = 1
        for site, cases in comparisons.items():
            bits = (fixed[site],) if site in fixed else (0,1)
            denominator *= len(bits)
            factors = Counter()
            for bit in bits:
                roots = cases[bit]
                if site in prefix:
                    if any(r not in prefix or prefix[site] < prefix[r] for r in roots):
                        continue
                    index = None
                else:
                    index = min((positions[r] for r in roots if r in positions), default=None)
                factors[index] += 1
            updated = Counter()
            for powers, coefficient in polynomial.items():
                for index, multiplicity in factors.items():
                    exponents = list(powers)
                    if index is not None:
                        exponents[index] += 1
                    updated[tuple(exponents)] += coefficient * multiplicity
            polynomial = updated
            if not polynomial:
                break
        for powers, coefficient in polynomial.items():
            divisor = denominator
            degree = 0
            for i, power in enumerate(powers,1):
                degree += power
                divisor *= degree+i
            probability += Fraction(coefficient,divisor)
    return probability


def joint_free(roots, branches, fixed, prefix):
    protections = [(root,pair) for root,incident in zip(roots,branches) for pair in incident]
    total = Fraction(1)
    for size in range(1,len(protections)+1):
        for selected in combinations(protections,size):
            total += (-1)**size * selected_row_probability(selected, fixed, prefix)
    return total


def conditional_row_bound(row, branches, fixed, prefix):
    """Conditional expectation of the Bonferroni upper bound on the final literal loss."""
    from protected_true_literals_on_pair_linear_clauses import THIN
    forced = {abs(lit): int(lit < 0) for lit in row}
    if any(v in fixed and fixed[v] != bit for v,bit in forced.items()):
        return Fraction(0)
    root_price = Fraction(1, 2**sum(v not in fixed for v in forced))
    active = [(abs(lit), branch, THIN[len(branch)]) for lit,branch in zip(row,branches)
              if len(branch) < len(THIN)]
    price = Fraction(1)
    for root,branch,weight in active:
        price -= weight * joint_free((root,), (branch,), fixed, prefix)
    for (u,a,x),(v,b,y) in combinations(active,2):
        price += x*y * joint_free((u,v), (a,b), fixed, prefix)
    return root_price * price


def deterministic_word(rows):
    """Derandomize the fixed local certificate, including on unbounded-occurrence sources."""
    rows = source_rows(rows)
    pair_set = {p for row in rows for p in combinations(sorted(map(abs,row)), 2)}
    if len(pair_set) != 3 * len(rows):
        raise ValueError("the exact local rank calculation requires pair-linear supports")
    neighborhoods = clause_neighborhoods(rows)
    sites = sorted({abs(lit) for row in rows for lit in row})
    fixed, prefix = {}, {}

    def price():
        return sum(conditional_row_bound(row, branches, fixed, prefix)
                   for row, branches in zip(rows, neighborhoods))

    previous = price()
    for v in sites:
        fixed[v] = 0
        left = price()
        if left <= previous:
            previous = left
        else:
            fixed[v] = 1
            previous = 2 * previous - left
    while len(prefix) < len(sites):
        rank = len(prefix)
        for v in sites:
            if v in prefix:
                continue
            prefix[v] = rank
            current = price()
            if current <= previous:
                previous = current
                break
            del prefix[v]
        else:
            raise ArithmeticError("no nonincreasing conditional priority choice")
    raw = protect_and_flip(rows, fixed, {v: -rank for v, rank in prefix.items()})
    failures = loss(rows, raw)
    if failures > previous:
        raise ArithmeticError("fixed certificate underestimates the actual source loss")
    return Witness(raw, failures, 1)
