"""Literal q-Horn recognition, repair, and the balanced-star deletion price."""

from collections import Counter, defaultdict
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from math import comb
from fractions import Fraction

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from conditional_implication_moments import restrict, solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import loss


def literal_weight(literal, weights):
    """Weights are doubled and given on positive literals."""
    weight = weights[abs(literal)]
    return weight if literal > 0 else 2-weight


def row_slack(doubled_sum):
    """Twice the nonnegative row contribution to 2d-s/2."""
    return 2-doubled_sum if doubled_sum <= 2 else 6-doubled_sum


def deletion_statistics(rows, weights):
    sums = [sum(literal_weight(lit, weights) for lit in row) for row in rows]
    return sum(s > 2 for s in sums), sum(map(row_slack, sums))


def fair_star_score(half=15):
    """Mean of min(unequal positive, unequal negative, all both-true / 2)."""
    numerator = 0
    for a, b in product(range(half+1), repeat=2):
        equal = 2*half-a-b
        unequal_choices = comb(half,a)*comb(half,b)*2**(a+b)
        for both_true in range(equal+1):
            numerator += unequal_choices*comb(equal,both_true)*min(2*a,2*b,both_true)
    return Fraction(numerator, 2**(4*half+1))


def pair_orientation(clauses):
    """Find an orientation with the fewest compulsory halves under all pair inequalities."""
    graph = nx.DiGraph()
    for row in clauses:
        for lit in row:
            graph.add_nodes_from((lit,-lit))
        for a,b in combinations(row,2):
            graph.add_edges_from(((a,-b),(b,-a)))
    condensation = nx.condensation(graph)
    part = condensation.graph["mapping"]
    opposite = {c:part[-lit] for lit,c in part.items()}
    self_dual = {c for c,other in opposite.items() if c == other}
    # A component between two self-dual classes has value zero in every chart.
    def reachable(dag):
        reached = set(self_dual)
        stack = list(reached)
        while stack:
            for target in dag.successors(stack.pop()):
                if target not in reached:
                    reached.add(target)
                    stack.append(target)
        return reached
    forced = reachable(condensation) & reachable(condensation.reverse(copy=False))
    # Contract the full convex zero set. A remaining minimal class and its
    # opposite maximal class can then be assigned opposite integral endpoints.
    zero = -1
    owner = {c:zero if c in forced else c for c in condensation}
    dag = nx.DiGraph()
    dag.add_nodes_from(set(owner.values()) | {zero})
    dag.add_edges_from((owner[a],owner[b]) for a,b in condensation.edges if owner[a] != owner[b])
    eligible = [c for c in dag if c != zero and dag.in_degree(c) == 0]
    heapify(eligible)
    values = {zero:1}
    while eligible:
        lo = heappop(eligible)
        if lo not in dag:
            continue
        hi = opposite[lo]
        if dag.in_degree(lo) or dag.out_degree(hi):
            raise ArithmeticError("the literal pair order lost its sign involution")
        affected = set(dag.successors(lo)) - {hi,zero}
        values[lo],values[hi] = 0,2
        dag.remove_nodes_from((lo,hi))
        for c in affected:
            if dag.in_degree(c) == 0:
                heappush(eligible,c)
    if set(dag) != {zero}:
        raise ArithmeticError("a nonfixed comparison class remained")
    weights = {v:values[owner[c]] for v,c in part.items() if v > 0}
    omitted = tuple(i for i,row in enumerate(clauses) if sum(literal_weight(l,weights) for l in row)>2)
    if any(len(clauses[i]) != 3 or any(weights[abs(l)] != 1 for l in clauses[i]) for i in omitted):
        raise ArithmeticError("an omitted clause is outside the forced quadratic triples")
    return weights,omitted


def qhorn_word(clauses, weights):
    """Forward chain integral heads, then satisfy the active residual on the half variables."""
    if any(sum(literal_weight(l,weights) for l in row)>2 for row in clauses):
        raise ValueError("every retained clause must meet its q-Horn weight budget")
    high = {v if w == 2 else -v for v,w in weights.items() if w != 1}
    forced = set()
    rules = []
    for row in clauses:
        head = next((l for l in row if l in high), None)
        if head is not None:
            rules.append(([-l for l in row if l != head],head))
    while True:
        new = {head for body,head in rules if head not in forced and all(l in forced for l in body)}
        if not new:
            break
        forced.update(new)
    word = {abs(l):int((l > 0) == (l in forced)) for l in high}
    binary = []
    for row in restrict(clauses,word):
        if not row:
            return None
        if len(row)>2:
            raise ArithmeticError("more than two free half literals survived")
        binary.append((row[0],row[-1]))
    tail = named_two_sat({v for v,w in weights.items() if w == 1}, binary)
    if tail is None:
        return None
    word.update(tail)
    if loss(clauses,word):
        raise ArithmeticError("the q-Horn word fails a retained clause")
    return word


def forced_small_scopes(rows):
    """Read all unit assignments identified by seven forbidden corners on one actual triple."""
    forbidden = defaultdict(set)
    for row in rows:
        ordered = sorted(row,key=abs)
        forbidden[tuple(map(abs,ordered))].add(tuple(int(l < 0) for l in ordered))
    pins = {}
    for scope,corners in forbidden.items():
        if len(corners) < 7:
            continue
        choices = [bits for bits in product(range(2),repeat=3) if bits not in corners]
        if not choices:
            return None
        for v,bit in zip(scope,choices[0],strict=True):
            if pins.setdefault(v,bit) != bit:
                return None
    return pins


def solve_received_clauses(rows, pins=None):
    """Obtain a candidate from the received literals and score every original clause."""
    pins = forced_small_scopes(rows) if pins is None else dict(pins)
    if pins is None:
        return None
    residual = restrict(rows,pins)
    weights,omitted = pair_orientation(residual)
    dropped = set(omitted)
    kept = [row for i,row in enumerate(residual) if i not in dropped]
    word = qhorn_word(kept,weights)
    if word is None:
        return None
    candidate = {abs(l):0 for row in rows for l in row} | pins | word
    return candidate, loss(rows,candidate), len(omitted), len(pins), sum(w == 1 for w in weights.values())


def saturated_chart(rows, half_sites):
    """Acquire all integral orientations in a quarter-deletion chart for a proposed half mask."""
    half_sites = set(half_sites)
    names = sorted({abs(l) for row in rows for l in row} - half_sites)
    index = {v:i for i,v in enumerate(names)}
    equations = []
    for row in rows:
        integral = [l for l in row if abs(l) not in half_sites]
        if len(integral) == 3:
            target = 1 ^ (sum(l < 0 for l in integral) % 2)
        elif len(integral) == 1:
            target = int(integral[0] < 0)
        else:
            return None
        equations.append((sum(1 << index[abs(l)] for l in integral),target))
    solution = solve_gf2(equations)
    if solution is None:
        return None
    return {v:2*((solution >> i)&1) for v,i in index.items()} | dict.fromkeys(half_sites,1)


def saturated_word(rows, weights, exact_bits=0):
    """Try the active binary formula, then the measured signed spanning forest and its complement."""
    from choosing_pivot_polarities_before_exterior_pairs import forest_word
    if deletion_statistics(rows,weights)[1]:
        raise ValueError("expected zero total q-Horn slack")
    fixed = {v:w//2 for v,w in weights.items() if w != 1}
    pairs = restrict(rows,fixed)
    if any(len(row) != 2 for row in pairs):
        raise ArithmeticError("a saturated clause left a nonbinary obligation")
    half = set(weights)-set(fixed)
    exact = named_two_sat(half,pairs)
    trial = exact if exact is not None else dict.fromkeys(half,0) | forest_word(pairs)
    if exact is None and exact_bits:
        graph = nx.Graph()
        graph.add_edges_from((abs(a),abs(b)) for a,b in pairs)
        for component in nx.connected_components(graph):
            if len(component) > exact_bits:
                continue
            local = [row for row in pairs if abs(row[0]) in component]
            sites = sorted(component)
            choices = (dict(zip(sites,bits,strict=True)) for bits in product(range(2),repeat=len(sites)))
            trial.update(min(choices,key=lambda word:loss(local,word)))
    words = [fixed | {v:b^flip for v,b in trial.items()} for flip in (0,1)]
    return min(((loss(rows,w),w) for w in words),key=lambda result:result[0])
