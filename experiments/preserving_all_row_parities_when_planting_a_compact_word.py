"""Plant every exterior-only clause while retaining each signed parity equation and pivot literal."""

from collections import Counter

from small_components_of_the_balanced_exterior import ExteriorComponents
from whole_component_pivot_laws import phase


def directed_rows(rows,half=15):
    model = ExteriorComponents(rows,half)
    return [(p,a,b) if abs(a) < abs(b) else (p,b,a) for p,a,b in model.rows]


def planted_twin(rows,plant,half=15):
    twin = []
    for p,a,b in directed_rows(rows,half):
        bit = plant[abs(a)]
        if bit not in (0,1):
            raise ValueError("each designated exterior endpoint needs a Boolean plant bit")
        first_negative = 1-bit
        second_negative = first_negative ^ int(a < 0) ^ int(b < 0)
        twin.append((p,-abs(a) if first_negative else abs(a),-abs(b) if second_negative else abs(b)))
    return twin


def head_weights(rows,word,half=15):
    weights = Counter()
    for p,a,b in directed_rows(rows,half):
        if word[abs(p)] == int(p < 0) and (word[abs(p)] ^ word[abs(a)] ^ word[abs(b)]) != phase((p,a,b)):
            weights[abs(a)] += 1
    return weights


def read_plant(rows,half=15):
    model = ExteriorComponents(rows,half)
    word = {v:0 for row in model.rows for v in map(abs,row)}
    votes = {}
    for _,a,_ in directed_rows(model.rows,half):
        bit = int(a > 0)
        if abs(a) in votes and votes[abs(a)] != bit:
            return None
        votes[abs(a)] = bit
    word.update(votes)
    return word
