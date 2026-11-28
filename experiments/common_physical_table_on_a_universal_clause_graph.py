"""Compile signed rows on a fixed clause graph with occurrence-priced cycles and optional private tags."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from crossed_control_rows_on_the_xor_path import PrintedXorRing
from depth_of_a_hidden_physical_sat_bit import growing_order, sharp_site_strengths
from sat_bit_beyond_a_fixed_spacer_order import ProtectedCutOrder
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles


class IncidenceCutCycles(NeutralCutCycles):
    """Reserve exactly two ports per old occurrence regardless of the largest variable degree."""
    def __init__(self, cut, replication):
        if type(replication) is not int or replication < 1:
            raise ValueError("replication must be a positive integer")
        degree = Counter(abs(x) for row in cut.clauses for x in row)
        m,u,R = cut.m,cut.bonus,replication
        old = [2*degree[v]*R+3 for v in range(3,3+3*m)]
        sizes = (0,(2*m+u)*R+3,(5*m+u)*R+3,*old,*([4*R+3]*(3*m)))
        self._allocate(cut,R,sizes,[(cut.anchor,m)])


def canonical_scopes(clauses):
    """Choose a public ordering for proper ternary scopes, including repeated whole clauses."""
    normalized = []
    for clause in clauses:
        if (len(clause) != 3 or any(type(z) is not int or z == 0 for z in clause)
                or len({abs(z) for z in clause}) != 3):
            raise ValueError("each base scope must contain three distinct named Boolean variables")
        normalized.append(tuple(sorted(clause,key=abs)))
    if not normalized:
        raise ValueError("the base gap formula must contain a clause")
    return sorted(normalized,key=lambda row: tuple(map(abs,row)))


def attach_tags(base, tag_bits=None):
    """Repeat the public base 32 times and add one proper four-clause tag per repeated base row."""
    base = canonical_scopes(base)
    m0 = 32*len(base)
    if tag_bits is None:
        tag_bits = [0]*m0
    if len(tag_bits) != m0 or any(b not in (0,1) for b in tag_bits):
        raise ValueError("supply exactly one hidden bit per repeated base clause")
    rows = base*32
    start = 1+max(abs(v) for row in base for v in row)
    for j,b in enumerate(tag_bits):
        z = start+3*j
        wanted = z if b else -z
        rows.extend((wanted,s*(z+1),t*(z+2)) for s,t in product((-1,1),repeat=2))
    return rows,tuple(start+3*j for j in range(m0))


def fixed_clause_layout(clauses, alpha, retained, *, replication=None):
    clauses = canonical_scopes(clauses)
    counts = Counter(abs(v) for row in clauses for v in row)
    cut = GuardedCut(clauses,alpha,max(counts.values()))
    if not 0 < F(alpha) <= F(1,8):
        raise ValueError("the uniform path size bound uses a calibration of at most one eighth")
    bounds = sharp_site_strengths(retained,alpha,100)
    R = bounds['replication'] if replication is None else replication
    return physical_layout_for_cut(cut, retained, bounds, R),bounds


def physical_layout_for_cut(cut, retained, bounds, replication):
    code = IncidenceCutCycles(cut,replication)
    ring = PrintedXorRing(code.width,bounds['repeats'],bounds['coupling'])
    return ProtectedCutOrder(code,ring,retained)


def enabled_raw_corners(n, clauses):
    """Normalize a raw 3-CNF to enabled proper signed triples on public padded names."""
    if type(n) is not int or n < 0:
        raise ValueError("supply the declared number of original variables")
    size = max(3,n+2)
    fresh = (n+1,n+2)
    enabled = set()
    for clause in clauses:
        if len(clause) > 3 or any(type(x) is not int or x == 0 or abs(x) > n for x in clause):
            raise ValueError("the input must be a 3-CNF on the declared variable names")
        terms = set(clause)
        if any(-x in terms for x in terms):
            continue
        if not terms:
            # All eight forbidden corners make the instance unsatisfiable.
            enabled.update(tuple(s*i for s,i in zip(signs,(1,2,3))) for signs in product((-1,1),repeat=3))
            continue
        missing = 3-len(terms)
        for signs in product((-1,1),repeat=missing):
            row = terms | {u*s for u,s in zip(fresh[:missing],signs)}
            enabled.add(tuple(sorted(row,key=abs)))
    return size,enabled


def universal_program(n, clauses):
    """Program the presence of each proper triple on a fixed n-variable 3-SAT scaffold."""
    size,enabled = enabled_raw_corners(n,clauses)
    rows = []
    index = 0
    for triple in combinations(range(1,size+1),3):
        for signs in product((-1,1),repeat=3):
            corner = tuple(s*x for s,x in zip(signs,triple))
            a,b,c = corner
            selector = size+1+4*index
            helper,first,last = selector+1,selector+2,selector+3
            rows.extend(((-selector,a,helper),(-helper,b,c)))
            wanted = selector if corner in enabled else -selector
            rows.extend((wanted,s*first,t*last) for s,t in product((-1,1),repeat=2))
            index += 1
    return rows


def programmed_sat_layout(n, clauses, retained, *, replication=None):
    program = universal_program(n,clauses)
    return fixed_clause_layout(program,F(1,len(program)),retained,replication=replication)


def feature_blocks(layout, clause, occurrence):
    """Signed change of the first informative coefficient when one old literal occurrence is negated."""
    if clause not in range(layout.code.cut.m) or occurrence not in range(3):
        raise ValueError("unknown old literal occurrence")
    first_edge = 12*clause+(0,6,9)[occurrence]
    code, c = layout.code,layout.controls
    for term in (first_edge,first_edge+1):
        old_sign = code.cut.edges[term][2]
        for rep in range(code.term_offsets[term],code.term_offsets[term+1]):
            for candidate in range(2):
                change = -1 if candidate == old_sign else 1
                for mate in range(2):
                    first = (8*rep+2*candidate+mate)*c*c
                    for block in range(first,first+c*c):
                        yield block,change


def block_indicator(layout, block, value):
    """One Boolean feature at actual signed native rows. The caller supplies a named bit lookup."""
    left,right,_ = layout.macro(block)
    equality = layout.ring.work+2*layout.distance*block
    def holds(original):
        return any(value(abs(lit)) == int(lit > 0) for lit in layout.ring.row(original))
    return int(holds(equality) and not holds(left) and not holds(right))


def signed_feature(layout, clause, occurrence, value):
    return sum(change*block_indicator(layout,block,value) for block,change in feature_blocks(layout,clause,occurrence))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retain',type=int,help='defaults to the uniform growing-order rule')
    parser.add_argument('--tags',help='use the supplied tag bits in public tag order, defaulting to all zero')
    parser.add_argument('--program-vars',type=int,help='compile the input 3-CNF directly on this many named variables')
    parser.add_argument('--replication',type=int)
    parser.add_argument('--row',type=int,action='append',default=[])
    args = parser.parse_args()
    base = json.load(sys.stdin)
    if args.program_vars is not None:
        if args.tags is not None or args.retain is None:
            parser.error("the direct 3-CNF program uses a fixed --retain value and its own input bits")
        layout,c = programmed_sat_layout(args.program_vars,base,args.retain,replication=args.replication)
        tags_count,degree = 0,args.retain
    else:
        tags = tuple(map(int,args.tags)) if args.tags is not None else None
        clauses,names = attach_tags(base,tags)
        tags_count = len(names)
        degree = growing_order(len(clauses)) if args.retain is None else args.retain
        layout,c = fixed_clause_layout(clauses,F(1,160),degree,replication=args.replication)
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    print(json.dumps(dict(base_clauses=len(base),tag_count=tags_count,clauses=layout.code.cut.m,
                          retained=degree,repeats=c['repeats'],spacer=c['spacer'],sites=layout.code.width,
                          rows=layout.ring.total,demand_after=layout.demand_after,
                          certified=layout.code.replication >= c['replication'],
                          signed_queries=[(i,layout.row(i)) for i in args.row])))


if __name__ == '__main__':
    main()
