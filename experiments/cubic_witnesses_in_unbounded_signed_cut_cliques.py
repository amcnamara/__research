"""Use whole-clause cubic terms inside a wide signed-cut residual block."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from gaussian_witnesses_on_signed_ordinary_triples import loss
from minimizing_planar_fano_bands import Factor, eliminate
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import (
    _physical_word, antibalanced_clique, cut_decomposition, exact_order, signed_graph,
)


def collision_events(triples):
    """Unsupported pairings or two different triples mapping to the same three pair indices."""
    for row in triples:
        for u,v in combinations(row,2):
            yield ((u,v),), 1
    for left,right in combinations(triples,2):
        shared = set(left) & set(right)
        a = [v for v in left if v not in shared]
        b = [v for v in right if v not in shared]
        for order in permutations(b):
            yield tuple(zip(a,order)), 2


def partner_probability(remaining, count):
    denominator = 1
    for already_chosen in range(count):
        denominator *= remaining - 2 * already_chosen - 1
    return Fraction(1, denominator)


def conditional_pairing(sites, triples):
    """Derandomize the isolated-triple lower bound on a uniform perfect matching."""
    free = sorted(sites)
    if len(free) % 2:
        free.append(0)  # The old sites are positive, so zero can serve as a dummy.
    fixed = {}
    while free:
        first, *partners = free
        remaining = len(free) - 2
        penalties = dict.fromkeys(partners, Fraction(0))
        # Stream the collision events. A common penalty for every partner can be omitted.
        for event, cost in collision_events(triples):
            unresolved = []
            for u, v in event:
                if u in fixed or v in fixed:
                    if fixed.get(u) != v:
                        break
                else:
                    unresolved.append((u, v))
            else:
                if not unresolved:
                    continue
                required = next(
                    (v if u == first else u for u, v in unresolved if first in (u, v)), None
                )
                if required is not None:
                    penalties[required] += cost * partner_probability(remaining, len(unresolved) - 1)
                elif 2 * len(unresolved) <= remaining:
                    # Matching to an endpoint rules out this otherwise compatible event.
                    charge = cost * partner_probability(remaining, len(unresolved))
                    for u, v in unresolved:
                        penalties[u] -= charge
                        penalties[v] -= charge
        partner = min(partners, key=lambda v: (penalties[v], v))
        fixed[first], fixed[partner] = partner, first
        free.remove(first)
        free.remove(partner)
    return [(u, v) for u, v in fixed.items() if u < v]


def balanced_pairs(sites, seed):
    order = sorted(sites)
    if len(order) % 2:
        order.append(0)
    if seed is not None:
        Random(seed).shuffle(order)
    return list(zip(order[::2], order[1::2]))


class CliqueSplit:
    """Fix cuts in the components outside a chosen old clique, folding one-site attachments."""

    def __init__(self, graph, marked, block):
        self.block = set(block)
        self.gauge = antibalanced_clique(graph,self.block)
        if self.gauge is None:
            raise ValueError("the selected old clique must switch to all disagreements")
        self.branch = {v:(v,0) for v in self.block}
        self.outside = {}
        self.components = self.pendant = 0
        for sites in nx.connected_components(graph.subgraph(graph.nodes-self.block)):
            if sites & marked:
                self.components += 1
                host = graph.subgraph(sites)
                leaves = {v for v in host if v<0 and host.degree(v)==1}
                core = host.subgraph(sites-leaves)
                word = cut_decomposition(core)[0]
                for v in leaves:
                    u=next(iter(host[v]))
                    word[v] = word[u] ^ host[u][v]["parity"]
                self.outside.update(word)
                self.pendant += len(leaves)
            else:
                contacts = {w for v in sites for w in graph[v] if w in self.block}
                if len(contacts)!=1:
                    raise ArithmeticError("an unmarked component reaches two clique sites")
                root=contacts.pop()
                word=cut_decomposition(graph.subgraph(sites|{root}))[0]
                self.branch.update({v:(root,word[v]^word[root]) for v in sites})

    def bindings(self,pairs):
        variables={}
        for i,pair in enumerate(pairs):
            for complement,v in enumerate(pair):
                if v:
                    variables[v]=(i,self.gauge[v]^complement)
        return {v:(variables[root][0],variables[root][1]^flip)
                for v,(root,flip) in self.branch.items()}

    def odd_polynomial(self,rows,bindings):
        terms=Counter()
        for row in rows:
            for support in ((row[0],),(row[1],),(row[2],),row):
                if sum(abs(a) in bindings for a in support)%2==0:
                    continue
                mask=set()
                parity=0
                for lit in support:
                    v=abs(lit)
                    parity ^= lit<0
                    if v in bindings:
                        i,flip=bindings[v]
                        mask.symmetric_difference_update((i,))
                        parity ^= flip
                    else:
                        parity ^= self.outside[v]
                terms[tuple(sorted(mask))] += (-1)**parity
        return {m:c for m,c in terms.items() if c}

    def words(self, bindings, bits):
        inside = {v:bits[i]^flip for v,(i,flip) in bindings.items() if v>0}
        outside = {v:b for v,b in self.outside.items() if v>0}
        for turn in range(2):
            relative = outside | {v:b^turn for v,b in inside.items()}
            yield relative
            yield {v:b^1 for v,b in relative.items()}


def fix_square(terms, length):
    """Maximize the conditional expected square one fair sign at a time."""
    terms=dict(terms)
    bits=[]
    for i in range(length):
        a,b=Counter(),Counter()
        for m,c in terms.items():
            if i in m:
                b[tuple(j for j in m if j!=i)] += c
            else:
                a[m] += c
        dot=sum(c*b[m] for m,c in a.items())
        bit=int(dot<0)
        for m,c in b.items():
            a[m] += (-1 if bit else 1)*c
        terms={m:c for m,c in a.items() if c}
        bits.append(bit)
    return bits,terms.get((),0)


def clean_triples(rows,block):
    inside=[tuple(sorted(map(abs,r))) for r in rows if all(abs(v) in block for v in r)]
    counts=Counter(pair for r in inside for pair in combinations(r,2))
    return [r for r in inside if all(counts[pair]==1 for pair in combinations(r,2))]


@dataclass
class SparseResult:
    raw: dict
    failures: int
    mode: str
    parameter: int
    block_size: int = 0
    marked: int = 0
    components: int = 0
    pendant: int = 0
    odd_square: int = 0


def rounded_block(rows, split, pairs, parameter, marked):
    bindings=split.bindings(pairs)
    polynomial=split.odd_polynomial(rows,bindings)
    square=sum(c*c for c in polynomial.values())
    bits,odd=fix_square(polynomial,len(pairs))
    if odd*odd<square:
        raise ArithmeticError("conditional squared norm decreased")
    raw=min(split.words(bindings,bits),key=lambda w:loss(rows,w))
    return SparseResult(raw,loss(rows,raw),"cubic",parameter,len(split.block),len(marked),
                        split.components,split.pendant,square)


def construct_sparse(rows, log_factor=1):
    """Bounded-time signed-input construction for the sparse density parameter alone."""
    rows = tuple(tuple(row) for row in rows)
    if not isinstance(log_factor, int) or log_factor < 0:
        raise ValueError("log_factor must be a nonnegative integer")
    graph, repeats = signed_graph(rows)
    size = len(rows)
    permitted = (3 * size - 1) // 32
    target = 2 * (size - 2 * permitted - 1) + repeats
    k = max(0, 4 * target - 2 * graph.number_of_edges() - len(graph) + 1)
    cut, marked, steps = cut_decomposition(graph)
    raw = {v: bit for v, bit in cut.items() if v > 0}
    flipped = {v: 1 - bit for v, bit in raw.items()}
    raw = min((raw, flipped), key=lambda word: loss(rows, word))
    best = SparseResult(raw, loss(rows, raw), "cut", k, marked=len(marked))
    if best.failures <= permitted:
        return best
    if sum(step.reward for step in steps) >= k or len(marked) > 3 * (k - 1):
        raise ArithmeticError("cut failure without the required residual")

    old_marked = {v for v in marked if v > 0}
    residual = graph.subgraph([v for v in graph if v > 0 and v not in marked])
    block = max(nx.biconnected_components(residual), key=len, default=set())
    large_threshold = 16 * (k + len(marked) + 9)
    if len(block) >= 4:
        split = CliqueSplit(graph, marked, block)
        for seed in (None, 0, 1, 2, 3):
            trial = rounded_block(rows, split, balanced_pairs(block, seed), k, marked)
            if trial.failures <= permitted:
                return trial
            if trial.failures < best.failures:
                best = trial
        if len(block) >= large_threshold:
            pairs = conditional_pairing(block, clean_triples(rows, block))
            trial = rounded_block(rows, split, pairs, k, marked)
            if trial.failures > permitted:
                raise ArithmeticError("certified large block missed the strict verifier")
            return trial

    order, width = exact_order(graph, old_marked)
    if min(k, width) > 9 + log_factor * size.bit_length():
        best.mode = "parameter limit"
        return best
    if width > large_threshold + len(marked):
        raise ArithmeticError("small-block fallback exceeded its proved width")
    factors = []
    for row in rows:
        sites = tuple(map(abs, row))
        false_word = tuple(literal < 0 for literal in row)
        factors.append(Factor(sites, {bits: int(bits == false_word) for bits in product((0, 1), repeat=3)}))
    optimum, raw, peak = eliminate(factors, order)
    if peak > width or loss(rows, raw) != optimum:
        raise ArithmeticError("sparse native backtrace lost its optimum")
    return SparseResult(raw, optimum, "exact", k, len(block), len(marked))


def sparse_printed_word(printed, log_factor=1):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = construct_sparse(rows, log_factor)
    word = _physical_word(printed, rows, decorated, mapping, result.raw, result.failures)
    return word, result
