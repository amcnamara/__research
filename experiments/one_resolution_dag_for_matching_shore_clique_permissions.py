"""Compile one fixed width-three parent DAG for every complementary matching-shore incidence."""

from itertools import combinations

from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, charge_arm, export_native_proof
from resolution_addresses_on_signed_half_clique_rows import address_proof
from triangle_refutations_on_joined_half_clique_permissions import sorter_upper_rows, wide_negative_unit
from width_three_consequences_of_numbered_clique_panels import LiteralGateProof, NumberedCliqueInput, internal, public_host


class MatchingShore:
    """Canonical numbered vertices: universal core, matched pairs, then the independent shore."""

    def __init__(self, n, pairs=None):
        if n < 6 or n % 2:
            raise ValueError("expected an even half-clique order of at least six")
        self.n = n
        self.first = n//2-3
        residual = n-self.first
        self.pairs = (residual+1)//4 if pairs is None else pairs
        self.sites = residual-2*self.pairs
        if self.pairs < 1 or self.sites < 1:
            raise ValueError("both shores must be nonempty")
        self.edges = tuple(combinations(range(n), 2))
        index = {pair: i for i, pair in enumerate(self.edges)}
        self.fixed = [int(a < self.first) for a, b in self.edges]
        self.incidences = []
        for i in range(self.pairs):
            a = self.first+2*i
            self.fixed[index[a, a+1]] = 1
        for j in range(self.sites):
            b = self.first+2*self.pairs+j
            for i in range(self.pairs):
                a = self.first+2*i
                self.incidences.append((index[a, b], index[a+1, b], (a, a+1, b)))

    def graph(self, choices, *, union=False):
        if not 0 <= choices < 1 << len(self.incidences):
            raise ValueError("word exceeds the number of complementary pairs")
        bits = self.fixed.copy()
        for i, (e, f, _) in enumerate(self.incidences):
            bit = choices >> i & 1
            bits[e], bits[f] = (1, 1) if union else (bit, 1-bit)
        return tuple(bits)


def complementary_triangle(native, e, f, endpoints):
    """Produce the common triple exclusion, with one inferred pivot and width at most three."""
    solver, host = native.solver, native.host
    resolve = solver.proof.resolve
    ze, zf = (internal(host.permissions[j]) for j in (e, f))
    first = len(host.fields)+1
    pe, pf = first+3*e, first+3*f
    u, v = internal(pe), internal(pf)
    # Fixed derivations live in the ordinary clause cache. Keep conditional
    # intermediate lines out of it until the two choices have the same conclusion.
    zero_u = native.zero(pe)
    swap_e = wide_negative_unit(solver, native.zero(pe+1), (v,))
    swap_f = wide_negative_unit(solver, native.zero(pf+1), (u,))
    finish = wide_negative_unit(solver, native.zero(pf), (u,))
    g = solver.gate("and", ze, zf)
    alias = solver.gate("or", -g, v)
    def fact(*row):
        return solver.facts[frozenset(row)]

    left = resolve(fact(-g, ze), native.raw((-host.permissions[e], pe, pe+1)), ze)
    left = resolve(left, swap_e, u+1)
    right = resolve(fact(-g, zf), native.raw((-host.permissions[f], -pf, pf+1)), zf)
    right = resolve(right, fact(alias, g), -g)
    right = resolve(right, swap_f, v+1)
    joint = resolve(left, right, v)
    drop_alias = resolve(joint, fact(-alias, -g, v), alias)
    drop_v = resolve(drop_alias, finish, v)
    denied_guard = resolve(drop_v, zero_u, u)
    assert solver.clause(denied_guard) == {-g}
    result = resolve(fact(g, -ze, -zf), denied_guard, g)
    a, b, c = (native.vertex[i+1] for i in endpoints)
    result = resolve(fact(ze, -a, -c), result, ze)
    result = resolve(fact(zf, -b, -c), result, zf)
    assert solver.clause(result) == {-a, -b, -c}
    # Fresh gate numbers are unchanged in the exported proof. Private names
    # return to their original physical numbering.
    joint_marker = frozenset((-g, pe, alias)), pf
    return result, joint_marker


def compile_shore_schema(n, pairs=None, *, excluded_states=None):
    """Compile a fixed layout, excluding one of 00, left-only, right-only per incidence."""
    layout = MatchingShore(n, pairs)
    host = public_host(n)
    k = len(layout.incidences)
    excluded = (0,)*k if excluded_states is None else tuple(excluded_states)
    if len(excluded) != k or any(value not in (0, 1, 2) for value in excluded):
        raise ValueError("expected one excluded ternary state per incidence")

    def numbered(graph):
        return NumberedCliqueInput([*host.clauses, *host.printed_permissions(graph)])

    # Only common denials are available when building the base physical deduction.
    union = list(layout.graph(0, union=True))
    base = list(layout.graph(0))
    for (e, f, _), state in zip(layout.incidences, excluded, strict=True):
        if state:
            fixed = e if state == 1 else f
            union[fixed] = base[fixed] = 0
    native = LiteralGateProof(numbered(union))
    data = numbered(base)
    native.input = data
    triple_reason = {}
    markers = {}
    for (e, f, triple), state in zip(layout.incidences, excluded, strict=True):
        if state:
            fixed = e if state == 1 else f
            triple_reason[triple] = native.forbidden[layout.edges[fixed]]
        else:
            triple_reason[triple], marker = complementary_triangle(native, e, f, triple)
            markers[marker] = len(markers)
    residual = range(layout.first, n)
    for tri in combinations(residual, 3):
        if tri not in triple_reason:
            fixed_edge = next(pair for pair in combinations(tri, 2) if pair in native.forbidden)
            triple_reason[tri] = native.forbidden[fixed_edge]

    context = sorter_upper_rows(native)
    plan = []
    for center in residual:
        colors = list(range(layout.first)) + [layout.first]*(n-layout.first)
        colors[center] += 1
        arm = ColorArm(center+1, tuple(colors), frozenset())
        plan.append(arm)
        exclusions = {pair: triple_reason[tuple(sorted((*pair, center)))]
                      for pair in combinations((v for v in residual if v != center), 2)}
        context.add(charge_arm(native, arm, guarded_exclusions=exclusions))
    root = native.solver.propagate(context, {})
    assert root is not None and not native.solver.clause(root)
    certificate = export_native_proof(native, tuple(plan), root)
    lines = [None]*len(markers)
    for i, step in enumerate(certificate.proof.steps):
        occurrence = markers.get((step.clause, abs(step.pivot)))
        if occurrence is not None:
            assert lines[occurrence] is None
            lines[occurrence] = i
    assert all(i is not None for i in lines)
    return layout, address_proof(data, certificate, lines), tuple(lines)
