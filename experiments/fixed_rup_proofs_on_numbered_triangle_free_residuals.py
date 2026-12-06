"""Generate byte-identical RUP and LRAT files using only original numbered variables."""

from dataclasses import dataclass
from itertools import combinations

from definitional_width_three_proofs_for_hall_row_sets import NarrowProof
from width_three_consequences_of_numbered_clique_panels import LiteralGateProof, NumberedCliqueInput, public_host


def ordered_rup(goal, candidates, clause):
    """Find an ordered unit trail, ending at a falsified reason under the negated goal."""
    true = {-v for v in goal}
    candidates = tuple(sorted(candidates))
    hints = []
    while True:
        old = len(true)
        for i in candidates:
            row = clause(i)
            if not true.isdisjoint(row):
                continue
            live = [lit for lit in row if -lit not in true]
            if len(live) > 1:
                continue
            hints.append(i)
            if not live:
                return tuple(hints)
            true.add(live[0])
        if old == len(true):
            raise ValueError("the supplied clauses do not unit-refute the negated goal")


class OriginalRup(NarrowProof):
    def record(self, literals, rule, parents=(), pivot=0):
        row = frozenset(literals)
        if len(row) <= 3:
            return super().record(row, rule, parents, pivot)
        if rule not in ("RUP", "exclusion") or any(-x in row for x in row):
            raise ValueError("wide clauses are allowed only for explicit AT deductions")
        if row not in self.facts:
            self.facts[row] = self.proof.add(row, rule, parents, pivot)
        return self.facts[row]

    def local(self, literals, context):
        target = frozenset(literals) - {-1}
        if 1 in target or any(-lit in target for lit in target):
            return None
        if target in self.facts:
            return self.facts[target]
        candidates = {i for i in context if i is not None}
        return self.record(target, "RUP", ordered_rup(target, candidates, self.clause))


@dataclass(frozen=True)
class FixedRup:
    order: int
    variables: int
    original_count: int
    # Each entry holds a clause and the actual ordered input/lemma numbers for its AT check.
    additions: tuple
    obstructions: tuple

    @property
    def triangles(self):
        return tuple(item for item in self.obstructions if len(self.additions[item[0]][0]) == 3)

    def drat(self):
        return b"".join((" ".join(map(str, (*row, 0)))+"\n").encode("ascii") for row,_ in self.additions)

    def lrat(self):
        return b"".join((" ".join(map(str, (i, *row, 0, *hints, 0)))+"\n").encode("ascii")
                        for i,(row,hints) in enumerate(self.additions, self.original_count+1))


def make_fixed_rup(n, *, forbidden_size=3):
    """Reserve the first h-t sites and test all t-subsets of the remaining sites."""
    if n < 6 or n % 2:
        raise ValueError("expected even order at least six")
    if not 3 <= forbidden_size <= n//2:
        raise ValueError("the forbidden clique size must lie between three and the threshold")
    host = public_host(n)
    edges = tuple(combinations(range(n), 2))
    reference = (1,)*len(edges)
    raw = [*host.clauses, *host.printed_permissions(reference)]
    data = NumberedCliqueInput(raw)
    native = LiteralGateProof(data, solver_factory=OriginalRup)
    solver = native.solver
    residual = tuple(range(n//2-forbidden_size, n))
    index = {pair: j for j,pair in enumerate(edges)}
    requirements = {}
    addresses = {}
    for a, b in combinations(residual, 2):
        j = index[a,b]
        left, right = native.vertex[a+1], native.vertex[b+1]
        low, _ = native.products[left, right]
        p = len(host.fields)+1+3*j
        requirements[a,b] = (solver.facts[frozenset((low,-left,-right))], native.zero(p), native.zero(p+1))
        addresses[a,b] = len(host.clauses)+8*j+8  # signed packet row, one-based physical address

    exclusions = {}
    switched_hints = {}
    for sites in combinations(residual, forbidden_size):
        pairs = tuple(combinations(sites, 2))
        target = tuple(-native.vertex[v+1] for v in sites)
        parents = tuple(i for pair in pairs for i in requirements[pair])
        line = solver.record(target, "exclusion", parents)
        assert solver.proof.steps[line].rule == "exclusion"
        exclusions[sites] = line
        switched_hints[line] = tuple(addresses[pair] for pair in pairs)

    common = {solver.facts[frozenset((native.success,))]}
    for _, _, _, _, conjunction, disjunction in native.comparators:
        common.update(conjunction | disjunction)
    for size in reversed(range(forbidden_size)):
        shorter = {}
        for sites in combinations(residual, size):
            parents = {exclusions[tuple(sorted((*sites, v)))] for v in residual if v not in sites}
            shorter[sites] = solver.local(tuple(-native.vertex[v+1] for v in sites), common | parents)
        exclusions = shorter
    root = exclusions[()]
    assert not solver.definitions and not solver.clause(root)

    def physical(literal):
        if abs(literal) == 1 or abs(literal) > data.variables+1:
            raise ValueError("RUP proof would use a nonphysical variable")
        return literal-1 if literal > 0 else literal+1

    used = solver.proof.trace(root)
    original = {i: tuple(physical(x) for x in solver.clause(i)) for i in used
                if solver.proof.steps[i].rule == "A"}
    needed = {frozenset(row) for row in original.values()}
    numbered = {}
    for j, row in enumerate(raw, 1):
        key = frozenset(row)
        if key in needed:
            numbered[key] = j
    assert needed == numbered.keys()
    lines = {i: numbered[frozenset(row)] for i,row in original.items()}
    # Every physical axiom used by this fixed prefix is independent of the permission bits.
    assert all(j <= len(host.clauses) or (j-len(host.clauses))%8 != 0 for j in lines.values())
    additions, tested_rows = [], []
    for i in used:
        step = solver.proof.steps[i]
        if step.rule == "A":
            continue
        assert step.rule in ("resolution", "RUP", "exclusion")
        row = tuple(sorted(map(physical, step.clause), key=abs))
        hints = tuple(lines[j] for j in step.parents)
        if i in switched_hints:
            tested_rows.append((len(additions), switched_hints[i]))
            hints += switched_hints[i]
        lines[i] = len(raw)+len(additions)+1
        additions.append((row,hints))
    assert additions[-1][0] == () and len(tested_rows) == len(switched_hints)
    return FixedRup(n, data.variables, len(raw), tuple(additions), tuple(tested_rows))


def write_dimacs(path, host, graph):
    """Write the genuine fixed body and the entire variable-signed permission suffix."""
    total = len(host.clauses)+8*len(graph)
    with open(path,"w",encoding="ascii",newline="\n") as out:
        out.write(f"p cnf {len(host.fields)+3*len(graph)} {total}\n")
        for section in (host.clauses,host.printed_permissions(graph)):
            out.writelines(f"{a} {b} {c} 0\n" for a,b,c in section)
