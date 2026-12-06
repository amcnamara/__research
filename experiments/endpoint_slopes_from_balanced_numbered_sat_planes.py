"""Read shared endpoint directions of signed affine squares and solve their two-label restrictions."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product

from affine_tables_after_signed_fork_cycles import extend_fork_assignment, lift_fork_bits, received_fork_pair
from binary_column_base_packing import LinearBasis
from css_regular_recognition import linear_solve
from implication_pair_selection import solve_binary
from minimum_normal_coordinates_on_signed_fork_rings import read_domains
from signed_cocircuits_on_numbered_sat_fork_planes import (
    cocircuit_numbered_pair, dependency_columns, measured_color_solution, packed_calibrated_words,
)


def measured_squares(columns):
    """Find all distinct four-element sets which are both dependent and a row-space support."""
    checks = dependency_columns(columns)
    pairs = {}
    owner = {}
    for i,j in combinations(range(len(columns)),2):
        key = (columns[i] ^ columns[j], checks[i] ^ checks[j])
        previous = pairs.setdefault(key,(i,j))
        if previous == (i,j):
            continue
        group = tuple(sorted((columns[i],columns[j],columns[previous[0]],columns[previous[1]])))
        for h in group:
            if owner.setdefault(h,group) != group:
                raise ValueError("four-column supports overlap")
    if set(owner) != set(columns):
        raise ValueError("the measured four-column supports do not cover the directions")
    return tuple(sorted(set(owner.values())))


@dataclass(frozen=True)
class Square:
    members: tuple
    origin: int
    left: int
    right: int
    slopes: tuple | None


def square_presentation(marks):
    groups = measured_squares(sorted(marks))
    planes = [frozenset(h ^ group[0] for h in group[1:]) for group in groups]
    frequency = Counter(h for plane in set(planes) for h in plane)
    vertices = sorted(h for h,count in frequency.items() if count >= 2)
    checked_basis = LinearBasis()
    for j,v in enumerate([*vertices,*(group[0] for group in groups)]):
        if not checked_basis.insert(v,j):
            raise ValueError("endpoint and private representatives are linearly dependent")
    squares = []
    for group,plane in zip(groups,planes,strict=True):
        endpoints = sorted(v for v in plane if frequency[v] >= 2)
        if len(endpoints) != 2:
            raise ValueError("a measured square does not have two identifiable shared directions")
        a,b = endpoints
        origin = group[0]
        slope = None
        if marks[origin] ^ marks[origin ^ a] ^ marks[origin ^ b] ^ marks[origin ^ a ^ b] == 0:
            slope = (marks[origin] ^ marks[origin ^ a], marks[origin] ^ marks[origin ^ b])
        squares.append(Square(group,origin,a,b,slope))
    return vertices, squares


def slope_functionals(marks, record=None):
    vertices,squares = square_presentation(marks)
    observed = defaultdict(set)
    for q in squares:
        if q.slopes is not None:
            observed[q.left].add(q.slopes[0])
            observed[q.right].add(q.slopes[1])
    if any(len(labels) > 2 for labels in observed.values()):
        raise ValueError("an endpoint has more than two observed slopes")
    domains = {}
    for v in vertices:
        values = sorted(observed[v]) or [0]
        domains[v] = values[0],values[-1]
    indices = {v: i for i,v in enumerate(vertices,1)}
    clauses = set()
    for q in squares:
        if q.slopes is None:
            continue
        for i,j in product(range(2),repeat=2):
            x,y = domains[q.left][i] ^ q.slopes[0], domains[q.right][j] ^ q.slopes[1]
            if x and y and x != y:
                clauses.add((indices[q.left] * (1-2*i),indices[q.right] * (1-2*j)))
    assignment = solve_binary(len(vertices),sorted(clauses))
    if record is not None:
        record.update(squares=len(squares), endpoints=len(vertices), binary_clauses=len(clauses),
                      balanced=sum(q.slopes is not None for q in squares))
    if assignment is None:
        raise ValueError("no compatible selection from the observed endpoint slopes")
    colors = {v: domains[v][indices[v] in assignment] for v in vertices}
    return complete_square_colors(marks,squares,colors)


def complete_square_colors(marks,squares,colors):
    colors = dict(colors)
    for q in squares:
        x,y = colors[q.left],colors[q.right]
        forbidden = {marks[q.origin ^ offset] ^ value for offset,value in
                     ((0,0),(q.left,x),(q.right,y),(q.left^q.right,x^y))}
        colors[q.origin] = next(c for c in range(4) if c not in forbidden)
    first,second = (linear_solve((h,(c >> i) & 1) for h,c in colors.items()) for i in range(2))
    if first is None or second is None:
        raise ArithmeticError("the verified endpoint and square representatives did not lift")
    return first,second


def slope_solution(equations, holes, record=None):
    return measured_color_solution(equations,holes,slope_functionals,record)


def slope_fork_word(counts, record=None):
    def solve(formula):
        data = read_domains(formula)
        if data is None:
            return None
        names,fixed,equations,holes = data
        return lift_fork_bits(formula,names,fixed,slope_solution(equations,holes,record))
    return extend_fork_assignment(counts, solve)


def slope_numbered_pair(printed, repetitions):
    printed = tuple(printed)
    new = received_fork_pair(printed,repetitions,slope_fork_word,"measured endpoint slopes")
    if not max(new.costs):
        return new
    prior = cocircuit_numbered_pair(printed,repetitions)
    return min((prior,new),key=lambda p: (max(p.costs),sum(p.costs)))


def slope_numbered_file(path, repetitions):
    from struct import iter_unpack
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    wire = PackedNative(path)
    for pair in packed_calibrated_words(wire, {"measured endpoint slopes": slope_fork_word}):
        if not max(pair.costs):
            return pair
    return slope_numbered_pair(iter_unpack("<iii", wire.rows), repetitions)
