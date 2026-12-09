"""All-input maximum bipartite matching with charged shared NOT gates."""

from dataclasses import dataclass
from itertools import combinations, permutations

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_shared_negations_on_matching_products import dual_rails
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from kleene_matching_on_partial_permissions import augmenting_matcher


@dataclass
class MaximumProgram:
    circuit: GateList
    incidence: tuple


def weight_maximum(n):
    """Recover ordinary permissions at weights 1 through n², and gate off the empty input."""
    if n < 1:
        raise ValueError('the shore size must be positive')
    size = n*n
    c = GateList(size)
    raw = list(range(size))
    counts,tape = sorted_counts(c,raw)
    levels = layer_flags(c,counts,list(range(1,size+1)))
    fewer = [c.zero]
    for level in levels[:-1]:
        fewer.append(c.either(fewer[-1],level))
    negative = invert_sort(c,tape,fewer)
    ordinary, named = augmenting_matcher(n,return_witness=True)
    output = dual_rails(c,ordinary,raw,negative)
    return MaximumProgram(c,tuple(c.both(counts[1],output[w][0]) for w in named))


def partial_matchings(n):
    return sorted(sum(1 << (n*i+j) for i,j in zip(rows,cols,strict=True))
                  for k in range(n+1) for rows in combinations(range(n),k)
                  for cols in permutations(range(n),k))


def maxima(allowed, words):
    legal = [w for w in words if not (w & ~allowed)]
    largest = max(w.bit_count() for w in legal)
    return [w for w in legal if w.bit_count() == largest]


# One synthesis certificate. Read in increasing input-mask order. Each digit
# indexes the increasing list of maximum matching masks in that input.
THREE_CHOICES = (
    '0001011201000011000001010001012300000001101100231101020201021301'
    '0100001110111012010200000122000000000000000000001100000001000000'
    '0000010101010000112112020012000000000000101000000010103000100000'
    '0000022200210000021100000222001000001001100000110000000000000000'
    '0001000101001200000000000001200100000001010001000020002000012001'
    '0001012301002300001001011001010200000000100105112001010210020103'
    '1100020101000000001010102001010200100000000100001131112120000203'
    '1000100200000000102001012001020310002001101200113002020310030305'
)


def three_table():
    words = partial_matchings(3)
    return [maxima(g,words)[int(digit)] for g,digit in enumerate(THREE_CHOICES)]


def change_levels(table):
    """Longest number of output decreases along an increasing input chain ending at each input."""
    levels = [0]*len(table)
    for g in range(1,len(table)):
        bits = g
        while bits:
            e = bits & -bits
            bits -= e
            h = g ^ e
            levels[g] = max(levels[g],levels[h]+bool(table[h] & ~table[g]))
    return levels


def three_maximum():
    table = three_table()
    levels = change_levels(table)
    if len(table) != 512 or levels[-1] != 7:
        raise ValueError('invalid three-shore-size certificate')
    c = GateList(9)
    terms = [c.one]
    for g in range(1,512):
        bit = g & -g
        terms.append(c.both(terms[g^bit],bit.bit_length()-1))
    thresholds = [c.one]
    for t in range(1,8):
        minimal = [terms[g] for g,r in enumerate(levels) if r >= t and
                   all(levels[g^(1<<e)] < t for e in range(9) if g >> e & 1)]
        thresholds.append(c.fold(14,minimal,0))
    flags = layer_flags(c,thresholds,list(range(8)))
    active = [c.both(term,flags[r]) for term,r in zip(terms,levels,strict=True)]
    incidence = tuple(c.fold(14,(active[g] for g,w in enumerate(table) if w >> e & 1),0)
                      for e in range(9))
    return MaximumProgram(c,incidence)
