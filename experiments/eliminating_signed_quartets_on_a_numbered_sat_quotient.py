"""Exact signed quartet minimization and back-substitution on a supplied site order."""

from collections import Counter, defaultdict
from bisect import bisect_right
from dataclasses import dataclass
from itertools import combinations

from zero_loss_moments_on_the_printed_five_row_source import lift_word
from weak_starts_from_the_signed_pivot_pair_quotient import (
    received_pivot_quotient, score_native_orientations, signed_type_counts,
)


@dataclass
class OrderedFit:
    word: dict
    loss: int
    unavoidable: int
    width: int
    stored_choices: int


class EliminationWidthExceeded(ValueError):
    """The supplied order exceeds the declared resource cap."""


def _index_map(bag, scope):
    """Map a separator assignment to its packed assignment on the factor's later sites."""
    bits = {v: 1 << j for j, v in enumerate(scope)}
    result = [0]
    for v in bag:
        delta = bits.get(v, 0)
        result += [old | delta for old in result]
    return result


def minimum_degree_order(counts, sites):
    """One input-derived fallback. Break all degree ties by the public site name."""
    graph = {v:set() for v in sites}
    totals = defaultdict(Counter)
    for scope, weights in counts.items():
        totals[tuple(sorted(scope))].update(weights)
    for scope, weights in totals.items():
        if weights[0] != weights[1]:
            for a,b in combinations(scope,2):
                graph[a].add(b)
                graph[b].add(a)
    order = []
    while graph:
        v = min(graph,key=lambda p:(len(graph[p]),p))
        neighbors = graph.pop(v)
        order.append(v)
        for site in neighbors:
            graph[site].discard(v)
            graph[site].update(neighbors-{site})
    return tuple(order)


def eliminate_quartets(counts, order, width_limit):
    """Choose all type bits exactly. Equal opposite weights contribute a constant."""
    order = tuple(order)
    where = {v: i for i, v in enumerate(order)}
    if len(where) != len(order) or type(width_limit) is not int or width_limit < 0:
        raise ValueError("expected a nonnegative width limit and distinct ordered sites")
    terms = defaultdict(Counter)
    for scope, weights in counts.items():
        if (len(scope) != 4 or len(set(scope)) != 4 or any(v not in where for v in scope)
                or any(b not in (0, 1) or type(w) is not int or w < 0 for b,w in weights.items())):
            raise ValueError("invalid signed quartet or site missing from the supplied order")
        terms[tuple(sorted(where[v] for v in scope))].update(weights)
    buckets = [[] for _ in order]
    unavoidable = 0
    for scope, weights in terms.items():
        floor = min(weights[0], weights[1])
        unavoidable += floor
        if weights[0] != weights[1]:
            table = tuple(weights[1 ^ (x.bit_count() % 2)] - floor for x in range(16))
            buckets[scope[0]].append((scope, table))

    loss = unavoidable
    trace = []
    width = 0
    for v, factors in enumerate(buckets):
        joint = {p for scope,_ in factors for p in scope if p != v}
        bag = tuple(sorted(joint))
        width = max(width, len(bag))
        if len(bag) > width_limit:
            raise EliminationWidthExceeded(f"order needs a separator of {len(bag)} sites at {order[v]!r}")
        size = 1 << len(bag)
        zero, one = [0]*size, [0]*size
        for scope, table in factors:
            assert scope[0] == v
            for x, partial in enumerate(_index_map(bag,scope[1:])):
                zero[x] += table[2*partial]
                one[x] += table[2*partial + 1]
        choices = bytes(int(b < a) for a,b in zip(zero,one))
        trace.append((bag,choices))
        if bag:
            message = tuple(map(min,zero,one))
            if all(value == message[0] for value in message):
                loss += message[0]
            else:
                buckets[bag[0]].append((bag,message))
        else:
            loss += min(zero[0],one[0])
        factors.clear()
    labels = [0]*len(order)
    for v in reversed(range(len(order))):
        bag, choices = trace[v]
        index = sum(labels[site] << j for j,site in enumerate(bag))
        labels[v] = choices[index]
    word = dict(zip(order,labels))
    replay = sum(w.get(1 ^ (sum(word[v] for v in scope) % 2),0) for scope,w in counts.items())
    if replay != loss:
        raise ArithmeticError("back-substitution changed the signed quartet loss")
    return OrderedFit(word,loss,unavoidable,width,sum(len(c) for _,c in trace))


@dataclass
class OrderedNativeWords:
    fit: OrderedFit
    observed_marks: int
    exterior: dict
    costs: tuple
    words: tuple


def numbered_order_words(printed, order, width_limit, *, received_marks=None, ordered_pivots=None):
    """Use a supplied cloud order, or the single minimum-degree fallback on the received data."""
    printed = tuple(printed)
    rows, decorated, mapping, checks, records, coordinates = received_pivot_quotient(
        printed, received_marks, ordered_pivots)
    counts = signed_type_counts(coordinates, records)
    if order is None:
        order = minimum_degree_order(counts,{coordinates[v][0] for v in checks.sampler.names})
    fit = eliminate_quartets(counts, order, width_limit)
    exterior = {v: fit.word.get(coordinates[v][0],0) ^ coordinates[v][1] for v in checks.sampler.names}
    raw = sum(w for sites,b,w in records if sum(exterior[v] for v in sites) % 2 != b)
    if raw != fit.loss or sum(checks.profile(exterior).values()) != raw:
        raise ArithmeticError("the original signed marks disagree with the quotient objective")
    costs, words = score_native_orientations(printed,rows,decorated,mapping,checks,exterior)
    return OrderedNativeWords(fit,len(records),exterior,costs,words)


@dataclass
class Packing:
    word: dict
    floor: int
    loss: int
    lower: int
    cycles: tuple


def certify_quartet_minimum(counts, sites):
    """Return a primal word and a lower certificate of paid, contradictory XOR circuits."""
    sites = tuple(sorted(sites))
    indices = {v:i for i,v in enumerate(sites)}
    rows = []
    floor = 0
    for scope, weights in counts.items():
        a,b = weights.get(0,0),weights.get(1,0)
        floor += min(a,b)
        if a != b:
            mask = sum(1 << indices[v] for v in scope)
            rows.append((abs(a-b),mask,int(b>a),scope))
    rows.sort(reverse=True)
    remaining = [w for w,_,_,_ in rows]
    basis = {}
    for _,mask,target,_ in rows:
        while mask and mask.bit_length() in basis:
            x,t = basis[mask.bit_length()]
            mask ^= x
            target ^= t
        if mask:
            basis[mask.bit_length()] = mask,target
    assignment = 0
    for length,(mask,target) in sorted(basis.items()):
        if (assignment & mask).bit_count() % 2 != target:
            assignment |= 1 << (length-1)
    word = {v:(assignment >> j) & 1 for j,v in enumerate(sites)}
    loss = floor + sum(w for w,mask,b,_ in rows if (assignment & mask).bit_count() % 2 != b)
    cycles = []
    while True:
        proofs = {}
        for j,(_,mask,b,_) in enumerate(rows):
            if not remaining[j]:
                continue
            trace = 1 << j
            while mask and mask.bit_length() in proofs:
                x,t,h = proofs[mask.bit_length()]
                mask ^= x
                b ^= t
                trace ^= h
            if mask:
                proofs[mask.bit_length()] = mask,b,trace
            elif b:
                break
        else:
            return Packing(word,floor,loss,floor+sum(p for p,_ in cycles),tuple(cycles))
        members = []
        while trace:
            bit = trace & -trace
            members.append(bit.bit_length()-1)
            trace ^= bit
        price = min(remaining[j] for j in members)
        for j in members:
            remaining[j] -= price
        cycles.append((price,tuple(rows[j][3] for j in members)))


def _pair_components(sites, equations):
    graph = {v:[] for v in sites}
    for a,b,shift in equations:
        graph[a].append((b,shift))
        graph[b].append((a,shift))
    components = {}
    for first in graph:
        if first in components:
            continue
        components[first] = first,0
        stack = [first]
        while stack:
            v = stack.pop()
            root,g = components[v]
            for other,shift in graph[v]:
                expected = root,g^shift
                if other in components:
                    if components[other] != expected:
                        return None
                else:
                    components[other] = expected
                    stack.append(other)
    return components


def opposite_positive_pairs(sites, positive_equations, counts, *, require_floor=True):
    """Fit the residual floor, or keep a feasible positive-bank word if requested."""
    components = _pair_components(sites,positive_equations)
    if components is None:
        return None
    residual = defaultdict(Counter)
    for scope, weights in counts.items():
        parity = set()
        shift = 0
        for v in scope:
            root,g = components[v]
            parity.symmetric_difference_update((root,))
            shift ^= g
        if len(parity) not in (0,2):
            raise ValueError("the marked quartet does not contain a connected positive pair")
        pair = tuple(sorted(parity))
        for target,weight in weights.items():
            residual[pair][target^shift] += weight
    cost = residual[()][1]
    preferred = []
    for pair,weights in residual.items():
        if not pair:
            continue
        cost += min(weights[0],weights[1])
        if weights[0] != weights[1]:
            preferred.append((*pair,int(weights[1]>weights[0])))
    roots = sorted({r for r,_ in components.values()})
    solved = _pair_components(roots,preferred)
    if solved is None:
        if require_floor:
            return None
        word = {v:g for v,(_,g) in components.items()}
        measured = sum(weights[1] for weights in residual.values())
        return word,measured
    word = {v:g ^ solved[r][1] for v,(r,g) in components.items()}
    return word,cost


class RepeatedFrameWord:
    """Complete random-access assignment at all original numbered physical addresses."""

    def __init__(self, inventory, copies, exterior, orientation, decorated, anchor=0):
        self.inventory = tuple(inventory)
        self.exterior = {v:b ^ orientation for v,b in exterior.items()}
        self.decorated, self.anchor = decorated, anchor
        self.ends, self.pivot_bits, self.private_words = [], [], []
        self.width = 13 if decorated else 10
        for frame, multiplicity in self.inventory:
            self.ends.append((self.ends[-1] if self.ends else 0) + copies*multiplicity)
            pairs = [tuple(self.exterior[abs(v)] ^ (v < 0) for v in frame[j:j+2])
                     for j in range(0,60,2)]
            unpaid = [sum(not (a or b) for a,b in bank) for bank in (pairs[:15],pairs[15:])]
            pivot = int(unpaid[0] > unpaid[1])
            self.pivot_bits.append(pivot)
            private = []
            for j,(a,b) in enumerate(pairs):
                truth = (pivot ^ int(j>=15)) | (a << 1) | (b << 2)
                local = lift_word(((1,2,3),),truth,decorated,anchor,False)
                private.append(local >> 4)
            self.private_words.append(private)
        self.exterior_count = max(abs(v) for frame,_ in self.inventory for v in frame)
        self.root = self.exterior_count + self.ends[-1] + 1
        self.size = self.root + 30*self.ends[-1]*self.width

    def bit(self, name):
        if not 1 <= name <= self.size:
            raise IndexError("physical name outside the numbered print")
        if name <= self.exterior_count:
            return self.exterior.get(name,0)
        if name < self.root:
            return self.pivot_bits[bisect_right(self.ends,name-self.exterior_count-1)]
        if name == self.root:
            return self.anchor
        raw, slot = divmod(name-self.root-1,self.width)
        pivot, row = divmod(raw,30)
        return (self.private_words[bisect_right(self.ends,pivot)][row] >> slot) & 1
