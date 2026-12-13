"""Acquire a viable core by projecting onto the two private starts per fork.

Every reduction below is for existence only. The original mixed-mask search,
four lock choices and conditioned pool counts determine the actual price.
"""

from collections import defaultdict
from itertools import product

from check_received_xor_groups_on_the_cubic_prism_torus import force_rows
from conditional_implication_moments import solve_gf2
from exact_pair_after_one_transposed_serial_prism_successor import (
    ActivatedSignals, ActiveFiber, MergedMarker, RestrictedCells, SignedGuard,
    SignedPaths, maximal, narrow, require)
from intersecting_signed_attachments_on_the_same_three_guard_selectors import equations
from reading_a_single_viable_pair_in_an_unpadded_six_use_prism_guard import forced


class Outside(ValueError):
    """This pattern needs another test. No negative conclusion is permitted."""


def opposite(row):
    return any(-x in row for x in row)


def simplify(rows,fixed):
    """Use units and pure literals for a witness, retaining all commitments."""
    rows = {frozenset(c) for c in rows if not opposite(c)}
    while rows:
        if not all(rows):
            return None
        literals = set().union(*rows)
        todo = {x for c in rows if len(c)==1 for x in c}
        todo.update(x for x in literals if -x not in literals)
        if not todo:
            break
        drop = {-x for x in todo}
        if todo&drop:
            return None
        fixed.update((abs(x),int(x>0)) for x in todo)
        rows = {c-drop for c in rows if not c&todo}
    return rows


def resolve(rows,targets=None,*,trace=None):
    """Davis–Putnam elimination without growth in row count or a width above three.

    With targets eliminate just these names. Otherwise take any names occurring
    at most once with each sign, recording reverse steps for all of them.
    """
    uses = defaultdict(set)
    for c in rows:
        for t in c:
            uses[t].add(c)
    def priority(x):
        return targets is not None or max(len(uses[x]),len(uses[-x]))<=1
    visiting = set(targets) if targets is not None else set(map(abs,uses))
    while visiting:
        x = visiting.pop()
        a,b = uses[x],uses[-x]
        if not priority(x) or not (a or b):
            continue
        if min(len(a),len(b))>1:
            raise Outside("nonstart occurs more than once both ways")
        new = set()
        for i,j in product(a,b):
            c = (i|j)-{x,-x}
            if not opposite(c):
                new.add(c)
        if any(len(c)>3 for c in new):
            if targets is None:
                continue
            raise Outside("nonstart projection too wide")
        if trace is not None:
            trace.append((x,[c-{x} for c in a]))
        touched = set()
        for c in a|b:
            for lit in c:
                uses[lit].remove(c)
                touched.add(abs(lit))
            rows.remove(c)
        for c in new:
            rows.add(c)
            for lit in c:
                uses[lit].add(c)
        if targets is None:
            visiting.update(touched-{x})
    return rows


def solve_starts(rows,stats,solver=None):
    trace = []
    f = resolve(rows,trace=trace)
    stats["projected"] = f.copy()
    by_scope = defaultdict(set)
    for c in f:
        scope = tuple(sorted(map(abs,c)))
        by_scope[scope].add(tuple(int(-x in c) for x in scope))
    stats["scopes"] = len(by_scope)
    out = (solver or solve_affine)(by_scope,stats)
    if out is None:
        return None
    # A variable missing after tautological resolution can be chosen freely.
    for x,clauses in reversed(trace):
        out[x] = int(any(not any(out.get(abs(t),0)==(t>0) for t in c) for c in clauses))
    return out


def solve_affine(by_scope,stats):
    checks = []
    for scope,forbidden in by_scope.items():
        good = set(product(range(2),repeat=len(scope)))-forbidden
        try:
            checks.extend(equations(scope,good))
        except ValueError as e:
            raise Outside("nonaffine signed start group") from e
    z = solve_gf2(checks)
    if z is None:
        return None
    return {x:(z>>(x-1))&1 for x in set().union(*by_scope)}


def satisfied(rows,values):
    return all(any(values[abs(t)]==(t>0) for t in c) for c in rows)


def project(rows,p,stats,solver=None):
    fixed = forced(p)
    if fixed is None:
        return None
    residual = narrow(rows,fixed)
    if residual is None:
        return None
    simple = simplify(residual,fixed)
    if simple is None:
        return None
    stats["initial"] = simple.copy()
    forks = [tuple(sorted(group)) for group in p.routes[0].values() if len(group)==2]
    starts = {x for group in forks for x in group}
    require(len(starts)==2*len(forks),"unmatched starts")
    system = simplify(resolve(simple,p.core-starts),fixed)
    if system is None:
        return None
    stats["starts"] = system.copy()
    forbidden = {frozenset((-x,-y)) for x,y in forks}
    if any(min(c)<0 and c not in forbidden for c in system):
        raise Outside("not a positive system with matching exclusions")

    rename = {}
    for x,y in forks:
        if x not in fixed and y not in fixed:
            rename.update({x:x,y:-x})
    oriented = set()
    for c in system:
        if min(c)>0:
            require(c<=rename.keys(),"unpaired positive use")
            row = frozenset(rename[x] for x in c)
            if not opposite(row):
                oriented.add(row)
    values = solve_starts(oriented,stats,solver)
    if values is None:
        return None
    word = {}
    for x in starts:
        t = rename.get(x)
        word[x] = int(values.get(abs(t),0)==(t>0)) if t else fixed.get(x,0)
    require(satisfied(system,word),"invalid lifted start mask")
    direct = maximal(narrow(rows,word),p.core-starts)
    require(direct is not None and satisfied(rows,direct|word),"did not lift a core")
    return direct|word


def find(rule,solver=None):
    """Return a witnessed positive group, certify no group, or decline."""
    stats = []
    outside = []
    for i,(rows,_,_,_) in enumerate(rule.cells):
        stats.append({})
        try:
            core = project(rows,rule.p,stats[-1],solver)
        except Outside as err:
            outside.append(str(err))
            continue
        if core is not None:
            return (i,core),stats
    if outside:
        raise Outside(outside[0])
    return None,stats


def representative(rule,first):
    """Select a legal lock and full private word from the priced group."""
    i,core = first
    _,conditioned,_,pattern = rule.cells[i]
    group = ActiveFiber(conditioned,core)
    for j in range(4):
        word = group.unrank(j)
        if all(word[x]==y for x,y in pattern.items()):
            require(satisfied(conditioned.rows,word),"bad private filling")
            return tuple(word[i] for i in range(1,len(word)+1))
    raise ArithmeticError("missing lock completion")


class MixedMarker(MergedMarker):
    """A received record, with no viability bit. Inherit the entire late sampler."""
    Guard = SignedGuard

    def __init__(self,rec,*,solver=None):
        self.rec = rec
        old = rec.edit.record
        self.g = self.Guard(old,allow_rail_first=True)
        self.p = SignedPaths(self.g.clauses)
        self.patterns = tuple(ActivatedSignals(self.g).equality(old,rec.edit.pair))
        self.rule = RestrictedCells(self.p,self.patterns)
        self.first = self.rule.acquire()
        self.stats = []
        if self.first is None:
            self.first,self.stats = find(self.rule,solver)
        self.credit = 0 if self.first is None else self.rule.mass(*self.first)

    def nonconstant(self):
        if self.first is None:
            return None
        word = representative(self.rule,self.first)
        pending = [(self.g.mark,self.g.inverted^1),*zip(self.g.primary,word,strict=True)]
        bits = force_rows(self.g,pending)
        require(bits.keys()==self.g.names and
                all(sum(bits[v] for v in c)==1 for c in self.g.rows),"unclosed gate")
        labels = self.g.lift({v for v,b in bits.items() if b})
        require(self.rec.edit.accepts(labels),"failed the successor equality")
        return labels
