"""Learn a passing four-site profile from the named rows and marks on separately learnable components."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from random import SystemRandom

import networkx as nx

from conditional_implication_moments import solve_gf2
from exterior_pair_waves_before_pivot_repair import role_rows
from interpolating_opposite_row_differences_on_the_near_odd_source import Candidate
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, exterior_pair, rename_marks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def pure_stars(groups):
    graph = nx.Graph()
    graph.add_edges_from((abs(a), abs(b)) for star in groups.values() for _, a, b in star)
    owner = {}
    for sites in nx.connected_components(graph):
        owner.update(dict.fromkeys(sites, min(sites)))
    blocks = defaultdict(list)
    for pivot, star in groups.items():
        components = {owner[abs(a)] for _, a, _ in star}
        if len(components) == 1:
            blocks[components.pop()].append(pivot)
    return blocks


def repetition_balanced_marks(groups):
    """Cycle through the 225 addresses of each repeated signed comparison table in received names."""
    counts = Counter()
    marks = {}
    for p,star in groups.items():
        sides = [sorted((exterior_pair(row), sum(v<0 for v in row)%2)
                        for row in star if (row[0]<0) == sign) for sign in (False, True)]
        sides.sort(key=lambda side: side[0][0])
        origin = sides[0][0][1]
        signature = tuple(tuple((edge,t^origin) for edge,t in side) for side in sides)
        left,right = divmod(counts[signature]%225,15)
        marks[p] = sides[0][left][0],sides[1][right][0]
        counts[signature] += 1
    error = sum(Fraction((n%225)*(225-n%225),225) for n in counts.values())/len(groups)
    return marks,error


def sampled_equations(local, count, rng):
    """Conditional on staying within the fair-bit budget, all mixture addresses are iid uniform."""
    population = local.sampler.pair_count
    limit = 2*population
    width = (limit-1).bit_length()
    attempts = (4*count).bit_length()
    sample = []
    for _ in range(count):
        for _ in range(attempts):
            address = rng.getrandbits(width)
            if address < limit:
                break
        else:
            return None
        if address < population:
            sample.append(local.sampler.equation(address))
        else:
            sample.append(local.ordered[(address-population)//225])
    return sample


def local_error(local, bits):
    misses = sum((mask & bits).bit_count()%2 ^ rhs for mask, rhs in local.ordered)
    return (Fraction(misses,len(local.ordered)) + local.sampler.pair_fraction(bits))/2


def learn_after_one_pair_deletion(local):
    """Try omitting all pivots incident on the two ends of one received exterior pair."""
    incident = defaultdict(set)
    edges = {}
    equations = []
    for i,star in enumerate(local.sampler.stars):
        reference,offset = star[0][0]
        equalities = []
        for side in star:
            for pair,target in side:
                incident[pair & -pair].add(i)
                incident[pair ^ (pair & -pair)].add(i)
                edges[pair] = None
                if pair != reference:
                    equalities.append((pair ^ reference, target ^ offset))
        equations.append(equalities)
    for pair in edges:
        first = pair & -pair
        removed = incident[first] | incident[pair ^ first]
        if 8*len(removed) > len(equations):
            continue
        word = solve_gf2(eq for i,star_eqs in enumerate(equations) if i not in removed for eq in star_eqs)
        if word is not None:
            return {v: (word>>i)&1 for i,v in enumerate(local.sampler.names)}
    return None


def learn_block(local, trials, rng):
    rank = local.sampler.rank
    for _ in range(trials):
        # A shorter first trial often succeeds before the sample size used in the proof.
        for count in (2*(rank+1), 12*(rank+1)):
            sample = sampled_equations(local, count, rng)
            if sample is None:
                continue
            word = solve_gf2(sample)
            if word is not None and local_error(local, word) <= Fraction(1,8):
                return {v: (word>>i)&1 for i, v in enumerate(local.sampler.names)}
    return None


@dataclass
class LearnedProfile:
    answer: Candidate
    discrepancies: dict
    solved_pivots: int
    solved_blocks: int


def learn_passing_profile(rows, marks, trials, rng=None, *, erase_pair=False):
    if type(trials) is not int or trials < 0 or (trials == 0 and not erase_pair):
        raise ValueError("supply a positive trial budget or select deterministic pair deletion")
    rng = SystemRandom() if rng is None else rng
    rows = tuple(rows)
    groups = role_rows(rows, set(marks))
    full = MarkedComparisons(rows, marks, set(marks))
    external = dict.fromkeys(full.sampler.names, 0)
    solved_pivots = solved_blocks = 0
    for pivots in pure_stars(groups).values():
        local_rows = (row for p in pivots for row in groups[p])
        local_marks = {p: marks[p] for p in pivots}
        local = MarkedComparisons(local_rows, local_marks, set(pivots))
        word = learn_after_one_pair_deletion(local) if erase_pair else None
        if word is None and trials:
            word = learn_block(local, trials, rng)
        if word is not None:
            external.update(word)
            solved_pivots += len(pivots)
            solved_blocks += 1
    packed = sum(external[v]<<i for i,v in enumerate(full.sampler.names))
    answer = full.sampler.score(packed)
    profile = full.profile(answer.word)
    marked_error = Fraction(sum(profile.values()),len(profile))
    if (answer.pair_error >= Fraction(137,440) or marked_error+Fraction(1,200) >= Fraction(137,440)
            or 32*answer.errors >= 3*len(rows)):
        return None
    return LearnedProfile(answer, profile, solved_pivots, solved_blocks)


def learn_printed_profile(printed, marks, trials, rng=None, *, erase_pair=False):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    inverse = {abs(printed_name): raw for raw, printed_name in mapping.items()}
    local = learn_passing_profile(rows, rename_marks(marks, inverse), trials, rng, erase_pair=erase_pair)
    if local is None:
        return None
    word = _physical_word(printed, rows, decorated, mapping, local.answer.word, local.answer.errors)
    profile = {abs(mapping[p]): bit for p, bit in local.discrepancies.items()}
    return word, local.answer.errors, profile
