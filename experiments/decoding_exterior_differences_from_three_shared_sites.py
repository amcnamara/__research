"""Vote on exterior differences using received four-site comparisons, then score both orientations."""

from collections import defaultdict
from fractions import Fraction
from itertools import groupby, product
from math import gcd, lcm

import networkx as nx

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import exterior_pair, rename_marks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def comparison_supports(groups, marks=None):
    if marks is not None and set(marks) != set(groups):
        raise ValueError("supply exactly one observed comparison for every designated pivot")
    for pivot,star in groups.items():
        sides = [[],[]]
        chosen = None if marks is None else {tuple(sorted(pair)) for pair in marks[pivot]}
        for row in star:
            pair = exterior_pair(row)
            if chosen is None or pair in chosen:
                sides[row[0]<0].append((pair,sum(v<0 for v in row)%2))
        if chosen is not None and tuple(map(len,sides)) != (1,1):
            raise ValueError("the named rows must occupy opposite banks")
        for (left,a),(right,b) in product(*sides):
            yield tuple(sorted(left+right)),a^b


def difference_votes(groups, marks=None):
    names = sorted({abs(v) for star in groups.values() for row in star for v in row[1:]})
    index = {v:i for i,v in enumerate(names)}
    width = max(1,(len(names)-1).bit_length())
    suffix = (1<<(width+1))-1
    records = []
    for sites,offset in comparison_supports(groups,marks):
        a,b,c,d = (index[v] for v in sites)
        for i,j,k,outside in ((a,b,c,d),(a,b,d,c),(a,c,d,b),(b,c,d,a)):
            triple = (((i<<width) | j)<<width) | k
            records.append((triple<<(width+1)) | (outside<<1) | offset)
    records.sort()
    votes = defaultdict(lambda:[0,0])
    for _,group in groupby(records,key=lambda item:item>>(width+1)):
        first = next(group) & suffix
        second = next(group,None)
        if second is None:
            continue
        counts = {first:1}
        other = second & suffix
        counts[other] = counts.get(other,0)+1
        for record in group:
            value = record & suffix
            counts[value] = counts.get(value,0)+1
        entries = list(counts.items())
        for pos,(left,left_count) in enumerate(entries):
            for right,right_count in entries[pos+1:]:
                u,v = names[left>>1],names[right>>1]
                if u != v:
                    votes[tuple(sorted((u,v)))][(left^right)&1] += left_count*right_count
    return names,dict(votes)


def majority_forest(names,votes):
    graph = nx.Graph()
    graph.add_nodes_from(names)
    for (u,v),(zero,one) in votes.items():
        if zero != one:
            graph.add_edge(u,v,weight=abs(zero-one),difference=int(one>zero))
    forest = nx.maximum_spanning_tree(graph)
    word = {}
    for root in names:
        if root not in word:
            word[root] = 0
            for u,v in nx.bfs_edges(forest,root):
                word[v] = word[u] ^ forest[u][v]["difference"]
    return word


def rational_power_words(names, votes, rounds):
    """Use integer multiples of the lazy signed walk, one starting column per site."""
    if type(rounds) is not int or rounds<0:
        raise ValueError("the number of matrix powers must be nonnegative")
    numbers = {v:i for i,v in enumerate(names)}
    degree = [0]*len(names)
    neighbors = [[] for _ in names]
    for (u,v),(zero,one) in votes.items():
        i,j = numbers[u],numbers[v]
        degree[i] += zero+one
        degree[j] += zero+one
        neighbors[i].append((j,zero-one))
        neighbors[j].append((i,zero-one))
    if not all(degree):
        return
    scale = lcm(*degree)
    factors = [scale//d for d in degree]
    for root in range(len(names)):
        values = [int(i==root) for i in range(len(names))]
        for _ in range(rounds):
            fresh = [scale*values[i]+factors[i]*sum(w*values[j] for j,w in row)
                     for i,row in enumerate(neighbors)]
            common = gcd(*fresh)
            if common:
                fresh = [v//common for v in fresh]
            if fresh == values:
                break
            values = fresh
        yield {v:int(value<0) for v,value in zip(names,values)}


def sufficient_power_rounds(site_count, precision):
    """Guarantee a column within additive precision of the least signed Rayleigh quotient."""
    precision = Fraction(precision)
    if type(site_count) is not int or site_count<1 or not 0<precision<1:
        raise ValueError("a positive site count and accuracy in (0,1) are required")
    return (2/precision).__ceil__() * (4*site_count/precision).__ceil__().bit_length()


def best_orientation(rows, exterior):
    choices = [optimal_word(rows,exterior),optimal_word(rows,{v:1-b for v,b in exterior.items()})]
    return min(((word,loss(rows,word)) for word in choices),key=lambda pair:pair[1])


def decode_rows(rows, marks=None, *, power_rounds=0):
    rows = tuple(rows)
    groups = role_rows(rows,None if marks is None else set(marks))
    ordered = tuple(row for star in groups.values() for row in star)
    names,votes = difference_votes(groups,marks)
    word,cost = best_orientation(ordered,majority_forest(names,votes))
    if cost and power_rounds:
        for exterior in rational_power_words(names,votes,power_rounds):
            other,actual = best_orientation(ordered,exterior)
            if actual<cost:
                word,cost = other,actual
            if cost == 0:
                break
    return word,cost,votes


def decode_printed(printed, marks=None, *, power_rounds=0):
    printed = tuple(printed)
    rows,decorated,mapping = recover_printed_junctions(printed)
    if marks is not None:
        inverse = {abs(v):raw for raw,v in mapping.items()}
        marks = rename_marks(marks,inverse)
    word,cost,_ = decode_rows(rows,marks,power_rounds=power_rounds)
    return _physical_word(printed,rows,decorated,mapping,word,cost),cost
