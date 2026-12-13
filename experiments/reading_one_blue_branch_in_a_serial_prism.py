"""Retarget a measured prism's two-name marginal to a serial guard input.

The ordered positive guard has a unique assignment when inactive.
On activation its primary variable j is read from a second-split source,
using all the original pair comparisons between distinct bundles. For the
first-row version conjugate the successor and keep the old physical tap.
"""

from dataclasses import replace

from linear_positive_triples_on_a_programmable_prism import Program
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def branch_slot(g, primary, inverse=False):
    """Find the ordinary or opposite slot of a signed primary's rail.

    g is a SignedGuard, primary is one-based, the slot is zero-based.
    Reading service bit 3*slot+1 with offset inverse returns that primary.
    """
    if not 1 <= primary <= len(g.primary):
        raise ValueError("unknown guarded primary")
    name = g.primary[primary-1]
    # Default true is the first member. A rail joins the two orientations
    # with a zero. The default via the original input guard gives name=0.
    for i,row in enumerate(g.rows):
        if (g.zero in row and name in row and len(set(row)) == 3
                and row[0] in g.default and name not in g.default):
            # Check that these really are opposite signals.
            if row[0] == g.zero:
                continue
            pos = 0 if inverse else row.index(name)
            slot = g.edges[3*i, 3*i+pos]
            if not 9*i <= slot < 9*i+3 or (slot%3 == 0) != bool(inverse):
                raise ValueError("expected the ordered first service layer")
            return slot
    raise ValueError("no rail for this primary")


def shifted_reserve(job, slot, inverse=False):
    """Recompile only the reserve on the original physical support."""
    from two_unmeasured_sat_names_in_a_parsimonious_prism import compile_exact_one_prism
    moved = compile_exact_one_prism(replace(job.circuit,marker=3*slot+1))
    if job.checks != moved.checks or job.ground_factor != moved.ground_factor:
        raise ValueError("reserve relocation changed the service constraints")
    site,phase = moved.probe
    return replace(moved,probe=(site,phase^int(inverse)))


def place_first(program, slot):
    """Move a whole outer row first. Return the labelled cover transport."""
    if not program.advances(3) or not 0 <= slot < program.m:
        raise ValueError("expected an exported slot in the first service class")
    j = int(not program.inverted)
    if (slot%3 == 0) != program.inverted or slot//3 == 0:
        raise ValueError("wrong default for marker or already in front")
    a = slot - slot%3
    b = [0,1,2] if (slot%3 == j) else [0,2,1]
    perm = list(range(3*program.m))
    for y,x in enumerate(b):
        perm[y],perm[a+x] = a+x,y
    # Conjugation transports cycles and preserves each service class.
    new = Program(tuple(perm[program.successor[v]] for v in perm),program.inverted)
    assert new.advances(3) and perm[slot]==j
    assert sum(x != y for x,y in zip(new.successor,program.successor))==12
    return new,tuple(perm[:program.m])


def amplified(n, formula, k):
    """Ordinary three-literal SAT to a viable exact-six input. No padding."""
    formula = tuple(map(tuple,formula))
    if (not formula or n<1 or k<1 or
            any(len(r)!=3 or any(not 1<=abs(x)<=n for x in r) for r in formula)):
        raise ValueError("need positive sizes and nonempty three-literal SAT")
    z = n+1
    base = z+len(formula)
    rows = [(-z,base+i+1) for i in range(k)]
    for t,(x,y,w) in enumerate(formula,z+1):
        rows.extend(((z,x,-t),(t,y,w)))
    g = SixGuard.compile(base+k,rows)
    probe = g.positions[g.routes.branches[z-1][0]]+1
    return g,probe


def precision_size(n, m, p):
    """Number of fresh binary clauses for floor error at most 2**(-p)."""
    if not all(type(i) is int and i >= 1 for i in (n,m,p)):
        raise ValueError("need positive input sizes and precision")
    h = 14*m + 4*(n+1+m)
    return 2*(7*h + p + 5)
