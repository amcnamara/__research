"""Native guard drift and sparse-core passage parameters for the equal-rate split walk."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

from repairing_printed_failed_clauses import failed


def potential4(guards, dummy):
    """Four times the site potential. The arguments are the two guards' joint and dummy one-counts."""
    return 21*guards*(32-guards)+6*dummy*(6-dummy)


@dataclass(frozen=True)
class GuardProfile:
    active_p: int
    active_q: int
    core_descents: int
    guard_descents: int
    dummy_descents: int
    guard_failures: int
    pin_failures: int
    arc_failures: int
    potential4: int
    # Sum of changes to 4V across the three equiprobable choices at every failed row.
    drift12: int

    @property
    def loss(self):
        return (self.core_descents+self.guard_descents+self.dummy_descents+
                self.guard_failures+self.pin_failures+self.arc_failures)

    @property
    def core_cost2(self):
        return 2*(self.core_descents+self.arc_failures)+219*self.pin_failures


def guard_profile(model, k, word):
    """Evaluate the potential, all pieces of the native loss, and its exact generator."""
    if model.work_count != 16*k or len(word) < model.clones:
        raise ValueError("expected a complete clone word on the paired split source")
    h, d = [0]*k, [0]*k
    active = set()
    core_desc = guard_desc = dummy_desc = 0
    for variable, fiber in model.fibers.items():
        bits = [word[i-1] for i in fiber]
        count = sum(bits)
        descents = sum(a > b for a, b in zip(bits, bits[1:]+bits[:1]))
        if variable <= 4*k:
            if count:
                active.add((variable-1)//2)
            core_desc += descents
        else:
            site, role = divmod(variable-4*k-1, 3)
            if role < 2:
                h[site] += count
                guard_desc += descents
            else:
                d[site] = count
                dummy_desc += descents
    drift12 = -42*guard_desc-12*dummy_desc
    pins = guards = arcs = 0
    for i, row in enumerate(model.effective[:model.work_count]):
        if not failed(row, word):
            continue
        if i >= 8*k:
            arcs += 1
            continue
        site, slot = divmod(i, 8)
        if slot < 2:
            pins += 1
            drift12 += 42*(31-2*h[site])
        else:
            guards += 1
            guard_change = (1 if row[0] > 0 else -1)+(1 if row[1] > 0 else -1)
            dummy_change = 1 if row[2] > 0 else -1
            drift12 += 21*((32-2*h[site])*guard_change-2)
            drift12 += 6*((6-2*d[site])*dummy_change-1)
    ap = sum(site < k for site in active)
    v4 = sum(potential4(a, b) for a, b in zip(h, d))
    return GuardProfile(ap, len(active)-ap, core_desc, guard_desc, dummy_desc, guards, pins, arcs, v4, drift12)


def sparse_basin(beta):
    """Return a fixed clock window and a rational sufficient initial fraction per shore size."""
    beta = F(beta)
    if not 0 < beta <= F(1, 2):
        raise ValueError("the registered threshold beta*k has zero < beta <= 1/2")
    maximum = F(2715, 2)
    deadline = ceil(2*(maximum+1)/beta)
    # exp(-8T/3) >= 2^(-4T), so this rational choice also works in the Yule tail.
    density = beta/(1832*(1 << (4*deadline)))
    return deadline, density
