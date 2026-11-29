"""Compare three-site votes, actual signed rows, named words and integer spectral rounding."""

from collections import Counter
from itertools import combinations
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from conditional_implication_moments import solve_gf2
from decoding_exterior_differences_from_three_shared_sites import (
    comparison_supports, decode_printed, decode_rows, difference_votes, majority_forest,
    rational_power_words,
)
from exterior_pair_waves_before_pivot_repair import role_rows
from one_marked_row_comparison_at_every_lifted_pivot import exterior_pair, rename_marks


ANCHORS = ((4,11,39),(7,24,80),(21,87,169))


def cyclic_templates(n):
    """Assign every actual row a different cyclic edge length, including the two crossed anchor pairings."""
    special = [((0,a),(b,c)) if leg==0 else ((1,b),(a,c)) for a,b,c in ANCHORS for leg in (0,1)]
    def length(pair):
        u,v = pair
        return min((u-v)%n,(v-u)%n)
    used = {length(pair) for star in special for pair in star}
    assert len(used) == 4*len(ANCHORS)
    lengths = iter(k for k in range(1,(n+1)//2) if k not in used)
    result = []
    for j in range(len(ANCHORS)):
        occupied = {v for pair in special[2*j]+special[2*j+1] for v in pair}
        for leg in (0,1):
            active,passive = special[2*j+leg]
            others = []
            for _ in range(28):
                k = next(lengths)
                u = next(i for i in range(n) if i not in occupied and (i+k)%n not in occupied)
                edge = u,(u+k)%n
                occupied.update(edge)
                others.append(edge)
            result.append([active]+others[:14]+[passive]+others[14:])
    return result


def cyclic_source(n, bad):
    templates = cyclic_templates(n)
    # The marked passive slot changes from negative to positive. Change an unmarked positive
    # passive slot at the same exterior name, using a bijection of translates in the other leg.
    compensate = {((i+templates[2*j+1][15][0]-templates[2*j][-1][0])%n,j) for i,j in bad}
    rows,marks = [],{}
    for i in range(n):
        for j in range(len(ANCHORS)):
            for leg in (0,1):
                p = n+1+(i*len(ANCHORS)+j)*2+leg
                star = []
                for b,(u,v) in enumerate(templates[2*j+leg]):
                    a,c = 1+(i+u)%n,1+(i+v)%n
                    if b<15:
                        row = p,a,-c
                    else:
                        sign = -1 if b < 22+leg else 1
                        flip = (leg==1 and b==15 and (i,j) in bad) or (
                            leg==0 and b==29 and (i,j) in compensate)
                        row = -p,(-sign if flip else sign)*a,sign*c
                    star.append(row)
                marks[p] = exterior_pair(star[0]),exterior_pair(star[15])
                rows.extend(star)
    return rows,marks


def literal_controls(n):
    bad = {(i,0) for i in range(0,n,17)}
    rows,marks = cyclic_source(n,bad)
    assert set(Counter(v for _,a,b in rows for v in (a,b)).values()) == {180}
    assert len({exterior_pair(row) for row in rows}) == len(rows)
    groups = role_rows(rows)
    eqs = list(comparison_supports(groups,marks))
    assert len(set(s for s,_ in eqs)) == len(eqs) and sum(t for _,t in eqs)==len(bad)
    assert solve_gf2((sum(1<<(v-1) for v in s),t) for s,t in eqs) is None
    names,votes = difference_votes(groups,marks)
    expected = {tuple(sorted((i+1,1+(i+1)%n))):[3-int((i,0) in bad),int((i,0) in bad)] for i in range(n)}
    assert votes == expected and names == list(range(1,n+1))
    received,mapping = transformed(rows,Random(13685))
    named = rename_marks(marks,mapping)
    result = []
    for tags in (named,None):
        word,cost,all_votes = decode_rows(received,tags)
        assert cost == literal_score(received,word) and 32*cost < 3*len(rows)
        result.append((len(all_votes),sum(sum(x) for x in all_votes.values()),cost))
    return len(rows),len(eqs),len(bad),result


def spectral_matching():
    rng = Random(17002)
    answers = []
    for n in (16,32,64):
        names = list(range(n))
        plant = dict.fromkeys(names,0) | {u:1 for u in names if rng.randrange(2)}
        votes = {}
        for u,v in combinations(names,2):
            matched = (u//2==v//2)
            label = plant[u]^plant[v]^matched
            votes[u,v] = [0,0]
            votes[u,v][label] = 2 if matched else 1
        forest = majority_forest(names,votes)
        assert sum(plant[u]!=forest[u] for u in names)==n//2
        words = list(rational_power_words(names,votes,12))
        assert all(len({x[u]^plant[u] for u in names})==1 for x in words)
        answers.append((n,len(votes),len(words)))
    return answers


def hidden(n):
    rng = Random(98891)
    rows,marks = cyclic_source(n,{(i,0) for i in range(0,n,23)})
    result = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        received,mapping = transformed([r for block in blocks for r in block],rng)
        del blocks
        word,cost = decode_printed(received,rename_marks(marks,mapping) if decorated else None)
        assert cost==literal_score(received,word) and 32*cost<3*len(rows)
        result.append((len(received),cost))
    return result


if __name__ == "__main__":
    print("Signed complete matching votes, forest errors and recovered power columns",spectral_matching())
    print("Finite linear templates, distinct marks, incorrect votes, tagged and untagged scores",
          literal_controls(367))
    print("Concealed native rows and verifier scores",hidden(367))
