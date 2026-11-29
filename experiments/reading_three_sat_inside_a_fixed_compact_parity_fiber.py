"""Represent one signed three-clause by two even literal corners in a recognizable full parity fiber."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations

from conditional_implication_moments import solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import loss
from realizing_odd_words_on_covers_of_whole_components import decoded_odd_word
from whole_component_pivot_laws import model_from_rows, phase


def connected_bounded_triples(clauses):
    """Satisfiability-preserving copy cycle from arbitrary proper 3-CNF, with at most five uses per name."""
    clauses = [tuple(row) for row in clauses]
    if not clauses or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in clauses):
        raise ValueError("nonempty proper 3-CNF required")
    first = 1+max(abs(v) for row in clauses for v in row)
    # All-true fresh chain sites connect the clause components without constraining any old bit.
    connected = clauses+[(row[0],first+i,first+i+1) for i,row in enumerate(clauses)]
    copies = {}
    fresh = 1
    result = []
    for row in connected:
        triple = []
        for lit in row:
            copies.setdefault(abs(lit),[]).append(fresh)
            triple.append(fresh if lit > 0 else -fresh)
            fresh += 1
        result.append(tuple(triple))
    for names in copies.values():
        if len(names) < 2:
            continue
        for a,b in zip(names,names[1:]+names[:1],strict=True):
            result.extend(((-a,b,fresh),(-a,b,-fresh)))
            fresh += 1
    return result


@dataclass
class ClauseFiber:
    rows: list
    clauses: list
    cells: list
    active: tuple

    def extend(self,terminals):
        """Attain exactly the number of false input clauses, with all named terminal bits held fixed."""
        numbered = sorted({abs(v) for row in self.rows for v in row})
        index = {v:i for i,v in enumerate(numbered)}
        pins = {abs(v):terminals[abs(v)] for row in self.clauses for v in row}
        if any(bit not in (0,1) for bit in pins.values()):
            raise ValueError("each terminal needs a Boolean value")
        for row,(h,x,y,z) in zip(self.clauses,self.cells,strict=True):
            u,v,w = [terminals[abs(lit)] ^ int(lit < 0) for lit in row]
            orientation = int(bool(v or w))
            pins.update({h:orientation,x:orientation^u,y:orientation^v,z:orientation^w})
        marked = set(self.active)
        system = [(1 << index[v],bit) for v,bit in pins.items()]
        system.extend((sum(1 << index[abs(v)] for v in row),phase(row) ^ (e in marked))
                      for e,row in enumerate(self.rows))
        value = solve_gf2(system)
        if value is None:
            raise ArithmeticError("the prescribed terminal assignment failed to extend")
        word = {v:(value >> i)&1 for v,i in index.items()}
        if loss(self.rows,word) != loss(self.clauses,terminals):
            raise ArithmeticError("the fixed-fiber extension changed the source clause count")
        return word


class BalancedRows:
    def __init__(self,first_free,half=15):
        self.next_name = first_free
        self.half = half
        self.rows = []

    def fresh(self):
        site = self.next_name
        self.next_name += 1
        return site

    def enforce_even(self,row):
        """Five odd rows sum to an evaluation that makes this specified row literal-even."""
        p,a,b = map(abs,row)
        q,r,w,i,j,k = (self.fresh() for _ in range(6))
        start = len(self.rows)
        self.rows.extend((row,(q,a,-w if phase(row) else w),(r,w,b),
                          (p,i,j),(q,j,k),(r,k,i)))
        return start

    def finish(self):
        counts = Counter(row[0] for row in self.rows)
        for p in sorted({abs(v) for v in counts}):
            for lit in (p,-p):
                if counts[lit] > self.half:
                    raise ValueError("a terminal exceeds its signed occurrence capacity")
                for _ in range(self.half-counts[lit]):
                    self.rows.append((lit,self.fresh(),self.fresh()))
        return model_from_rows(self.rows,self.half).rows


def clause_fiber(clauses,half=15):
    clauses = [tuple(row) for row in clauses]
    if not clauses or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in clauses):
        raise ValueError("the signed input must have three different sites per clause")
    builder = BalancedRows(1+max(abs(x) for row in clauses for x in row),half)
    cells,active = [],[]
    for u,v,w in clauses:
        h,x,y,z,r,leaf,marker = (builder.fresh() for _ in range(7))
        cells.append((h,x,y,z))
        active.append(builder.enforce_even((u,h,x)))
        builder.rows.extend(((v,h,-y),(w,h,-z)))
        active.append(builder.enforce_even((r,-y,-z)))
        builder.rows.append((marker,x,leaf))
    return ClauseFiber(builder.finish(),clauses,cells,tuple(active))


def marked_rows(rows,half=15):
    """Read the two charged main edges from degrees and the three named sockets of each helper."""
    model = model_from_rows(rows,half)
    position = {row:e for e,row in enumerate(model.rows)}
    helpers = {frozenset(model.interaction[c]) for c,sites in model.sites.items()
               if len(sites) == 3 and len(model.by_component[c]) == 3}
    marked = []
    for c,sites in model.sites.items():
        if len(sites) != 7:
            continue
        local = model.by_component[c]
        degree = Counter(abs(v) for _,a,b in local for v in (a,b))
        for triple in combinations(local,3):
            if frozenset(abs(row[0]) for row in triple) not in helpers:
                continue
            endpoints = Counter(abs(v) for _,a,b in triple for v in (a,b))
            if len(endpoints) != 3 or any(d != 2 for d in endpoints.values()):
                continue
            center = [row for row in triple if all(degree[abs(v)] >= 3 for v in row[1:])]
            if len(center) == 1:
                marked.append(position[center[0]])
    return tuple(sorted(marked))


def selected_center(rows,half=15):
    marked = set(marked_rows(rows,half))
    order = [j for j in range(len(rows)) if j not in marked]+sorted(marked)
    center,_,_,_ = decoded_odd_word([rows[j] for j in order],half)
    return center


def unrestricted_word(rows,half=15):
    model = model_from_rows(rows,half)
    helpers = {row for c,sites in model.sites.items() if len(sites) == 3
               for row in model.by_component[c]}
    order = [row for row in model.rows if row not in helpers]+[row for row in model.rows if row in helpers]
    word,cost,_,_ = decoded_odd_word(order,half)
    return word,cost
