"""Project pairs of pivot choices to 2-SAT and score their original ternary clauses."""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import product

from conditional_implication_moments import solve_gf2
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from implication_pair_selection import solve_binary
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def matching_sides(rows, designation=None):
    groups = role_rows(rows, designation)
    return {
        (pivot, bit): tuple((a,b) for p,a,b in group if (p < 0) == bit)
        for pivot,group in groups.items() for bit in (0,1)
    }


def parity_error(edges, word):
    return sum((word[abs(a)] ^ word[abs(b)]) != (1 ^ (a < 0) ^ (b < 0))
               for a,b in edges)


def forest_word(edges):
    """Satisfy a spanning forest, retaining parallel edges for the final score."""
    graph = defaultdict(list)
    for a,b in edges:
        u,v = abs(a),abs(b)
        difference = 1 ^ (a < 0) ^ (b < 0)
        graph[u].append((v,difference))
        graph[v].append((u,difference))
    word = {}
    for root in graph:
        if root in word:
            continue
        word[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v,difference in graph[u]:
                if v not in word:
                    word[v] = word[u] ^ difference
                    queue.append(v)
    return word


def _pivots_sharing_two_sites(supports):
    sites = defaultdict(set)
    for (pivot,_),support in supports.items():
        sites[pivot].update(support)
    incident = defaultdict(list)
    for pivot,support in sites.items():
        for v in support:
            incident[v].append(pivot)
    for pivot in sorted(sites):
        seen, shared_twice = set(), set()
        for v in sites[pivot]:
            for other in incident[v]:
                if other > pivot:
                    if other in seen:
                        shared_twice.add(other)
                    seen.add(other)
        for other in sorted(shared_twice):
            yield pivot,other


def pair_clauses(sides):
    """Each inconsistent union forbids exactly the specified pair of orientations."""
    supports = {key: {abs(v) for edge in edges for v in edge} for key,edges in sides.items()}
    clauses = []
    for p,q in _pivots_sharing_two_sites(supports):
        for a,b in product((0,1),repeat=2):
            first,second = (p,a),(q,b)
            shared = supports[first] & supports[second]
            if len(shared) < 2:
                continue
            # The two sides are matchings. Every vertex of an alternating cycle is shared.
            edges = [(u,v) for u,v in sides[first]+sides[second]
                     if abs(u) in shared and abs(v) in shared]
            if edges and parity_error(edges,forest_word(edges)):
                clauses.append((-p if a else p, -q if b else q))
    return tuple(clauses)


def named_two_sat(variables, clauses):
    names = sorted(variables)
    indices = {name:index for index,name in enumerate(names,1)}
    encoded = [tuple(indices[abs(v)] * (1 if v>0 else -1) for v in row) for row in clauses]
    ones = solve_binary(len(names),encoded)
    if ones is None:
        return None
    return {v:int(indices[v] in ones) for v in names}


@dataclass
class Completion:
    word: dict
    parity_errors: int
    failed_rows: int


def complete_orientation(rows, sides, orientation):
    pivots = {p for p,_ in sides}
    if set(orientation) != pivots or any(bit not in (0,1) for bit in orientation.values()):
        raise ValueError("one bit is required for each pivot")
    active = [edge for p in sorted(pivots) for edge in sides[p,orientation[p]]]
    exterior = {abs(v) for edges in sides.values() for edge in edges for v in edge}
    forest = dict.fromkeys(exterior,0) | forest_word(active)
    t = parity_error(active,forest)
    word = dict(orientation) | forest
    complement = dict(orientation) | {v:1-bit for v,bit in forest.items()}
    failed,opposite = loss(rows,word),loss(rows,complement)
    if failed+opposite != t:
        raise ArithmeticError("complement scores disagree with active parity errors")
    if opposite < failed:
        word,failed = complement,opposite
    # A fixed pivot word leaves an ordinary 2-CNF. A zero-loss completion can
    # exist even if the active opposite-literal equations are inconsistent.
    if failed:
        perfect = named_two_sat(exterior,active)
        if perfect is not None:
            word = dict(orientation) | perfect
            failed = loss(rows,word)
            if failed:
                raise ArithmeticError("active binary witness failed an original row")
    return Completion(word,parity_error(active,word),failed)


def pair_trial(rows, designation=None):
    rows = tuple(tuple(row) for row in rows)
    sides = matching_sides(rows,designation)
    clauses = pair_clauses(sides)
    orientation = named_two_sat({p for p,_ in sides},clauses)
    return clauses, None if orientation is None else complete_orientation(rows,sides,orientation)


def odd_literal_word(rows):
    """A full signed-input control on sources with simultaneous odd literal parity."""
    rows = tuple(tuple(row) for row in rows)
    if any(len(row) != 3 or any(type(v) is not int or v == 0 for v in row)
           or len(set(map(abs,row))) != 3 for row in rows):
        raise ValueError("expected proper signed integer triples")
    names = sorted({abs(v) for row in rows for v in row})
    index = {v:i for i,v in enumerate(names)}
    equations = [(sum(1<<index[abs(v)] for v in row),1 ^ (sum(v<0 for v in row)%2))
                 for row in rows]
    solution = solve_gf2(equations)
    if solution is None:
        return None
    word = {v:(solution>>i)&1 for i,v in enumerate(names)}
    if loss(rows,word):
        raise ArithmeticError("an odd literal triple was false")
    return word


def printed_trial(printed, designated_names=None, *, use_odd=False, pivot_bits=None):
    printed = tuple(tuple(row) for row in printed)
    source,decorated,mapping = recover_printed_junctions(printed)
    if use_odd:
        if pivot_bits is not None:
            raise ValueError("use either the affine control or a prescribed orientation")
        word = odd_literal_word(source)
    elif pivot_bits is not None:
        if any(v <= 0 or b not in (0,1) for v,b in pivot_bits.items()):
            raise ValueError("expected received positive pivot names and bits")
        orientation = {v:pivot_bits[abs(image)] ^ (image < 0)
                       for v,image in mapping.items() if abs(image) in pivot_bits}
        if len(orientation) != len(pivot_bits):
            raise ValueError("unrecognized pivot name in the prescribed orientation")
        sides = matching_sides(source,orientation)
        word = complete_orientation(source,sides,orientation).word
    else:
        designation = None
        if designated_names is not None:
            names = set(map(abs,designated_names))
            designation = {v for v,image in mapping.items() if abs(image) in names}
            if len(designation) != len(names):
                raise ValueError("unrecognized supplied pivot name")
        _,result = pair_trial(source,designation)
        word = None if result is None else result.word
    if word is None:
        return None
    score = loss(source,word)
    return _physical_word(printed,source,decorated,mapping,word,score), score
