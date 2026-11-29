"""Sample affine exterior equations from the two polarities of balanced pivot rows."""

from dataclasses import dataclass
from fractions import Fraction as F
from random import SystemRandom

from conditional_implication_moments import solve_gf2
from equality_sign_queries import rank
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def integer_weights(probabilities, tolerance):
    """Fixed relative-accuracy integer weights on an explicitly supplied finite support."""
    mass = [F(p) for p in probabilities]
    tolerance = F(tolerance)
    if not mass or sum(mass) != 1 or min(mass) < 0 or not 0 < tolerance < 1:
        raise ValueError("expected a probability distribution and tolerance in (0,1)")
    smallest = min(p for p in mass if p)
    denominator = (1/(tolerance*smallest)).__ceil__()
    return tuple((denominator*p).__ceil__() for p in mass)


@dataclass
class Candidate:
    word: dict
    errors: int
    pair_error: F


class CrossRowSampler:
    def __init__(self, rows, designation=None, *, samples_per_rank=3):
        if type(samples_per_rank) is not int or samples_per_rank < 1:
            raise ValueError("samples per rank must be a positive integer")
        groups = role_rows(rows,designation)
        self.rows = tuple(row for star in groups.values() for row in star)
        self.names = sorted({abs(v) for _,a,b in self.rows for v in (a,b)})
        sites = {v:j for j,v in enumerate(self.names)}
        self.stars = []
        generators = []
        for group in groups.values():
            sides = ([],[])
            for p,a,b in group:
                mask = (1<<sites[abs(a)]) ^ (1<<sites[abs(b)])
                # d_e is the desired pivot bit for odd literal parity.
                offset = 1 ^ (p<0) ^ (a<0) ^ (b<0)
                sides[p<0].append((mask,offset))
            self.stars.append(sides)
            first = sides[0][0][0]
            generators.extend(first^mask for side in sides for mask,_ in side)
        self.rank = rank(generators)
        self.draws = samples_per_rank*(self.rank+1)
        self.pair_count = 225*len(self.stars)

    def equation(self, address):
        if not 0<=address<self.pair_count:
            raise ValueError("cross-polarity pair address outside the source")
        star,pair = divmod(address,225)
        positive,negative = divmod(pair,15)
        (a,i),(b,j) = self.stars[star][0][positive], self.stars[star][1][negative]
        return a^b,i^j

    def pair_fraction(self, bits):
        wrong = 0
        for positive,negative in self.stars:
            left = sum(((mask&bits).bit_count()%2)^offset for mask,offset in positive)
            right = sum(((mask&bits).bit_count()%2)^offset for mask,offset in negative)
            wrong += left*(15-right)+(15-left)*right
        return F(wrong,self.pair_count)

    def score(self, bits):
        external = {v:(bits>>i)&1 for i,v in enumerate(self.names)}
        choices = [optimal_word(self.rows,external),
                   optimal_word(self.rows,{v:1-b for v,b in external.items()})]
        best = min(choices,key=lambda word:loss(self.rows,word))
        return Candidate(best,loss(self.rows,best),self.pair_fraction(bits))

    def interpolate(self, addresses):
        solution = solve_gf2(self.equation(index) for index in addresses)
        return None if solution is None else self.score(solution)

    def trial(self, rng):
        # Conditional on passing the bit cap, these are independent uniform pair addresses.
        width = (self.pair_count-1).bit_length()
        max_attempts = (4*self.draws).bit_length()
        addresses = []
        for _ in range(self.draws):
            for _ in range(max_attempts):
                index = rng.getrandbits(width)
                if index < self.pair_count:
                    addresses.append(index)
                    break
            else:
                return None
        return self.interpolate(addresses)

    def passing_word(self, trials, rng=None):
        if type(trials) is not int or trials<1:
            raise ValueError("expected a positive trial budget")
        rng = SystemRandom() if rng is None else rng
        for _ in range(trials):
            result = self.trial(rng)
            if result is not None and 32*result.errors < 3*len(self.rows):
                return result
        return None


def passing_printed(printed, trials, rng=None, designated_names=None, *, samples_per_rank=3):
    printed = tuple(tuple(row) for row in printed)
    rows,decorated,mapping = recover_printed_junctions(printed)
    designation = None
    if designated_names is not None:
        supplied = set(map(abs,designated_names))
        designation = {v for v,image in mapping.items() if abs(image) in supplied}
        if len(designation)!=len(supplied):
            raise ValueError("a supplied pivot name was not recovered")
    result = CrossRowSampler(rows,designation,samples_per_rank=samples_per_rank).passing_word(trials,rng)
    if result is None:
        return None
    word = _physical_word(printed,rows,decorated,mapping,result.word,result.errors)
    return word,result
