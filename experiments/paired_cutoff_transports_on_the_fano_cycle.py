"""Tight probability exchanges on adjacent cutoff blocks on either registered Fano printer."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache

from finite_edit_costs_on_the_thermal_fano_cycle import RATIO_ENDPOINTS, preferred_joint
from passive_packet_perfect_sample import weighted_index
from reverse_cutoff_transport_on_fano_blocks import (
    GOOD, IMPERFECT, ONE, ZERO, ReverseFanoTransport, arrival, choose_enclosed, disintegrate)


SCALE = 1 << 24


def right_groups(b, left):
    if b:
        return (58,), sorted(ONE)
    if left == 58:
        return sorted(ONE), sorted(ZERO)
    if left in ONE:
        return sorted(ZERO), sorted(ONE)
    return (),()


def local_floors(h,decorated):
    lower = {}
    for b in (0,1):
        ends = [preferred_joint(h,F(p,1000),b) for p in RATIO_ENDPOINTS[decorated]]
        for y in GOOD:
            for x in range(128):
                floor = min(t[y].get(x,0) for t in ends)-F(1,1 << 56)
                if floor > 0:
                    value = int(SCALE*floor)
                    if value:
                        lower[b,y,x] = value
    return lower


@cache
def exchanges(h, decorated):
    """Disjoint capacity budgets for mass transfers; each integer unit is 1/SCALE^2."""
    floors = local_floors(h,decorated)
    swaps = []
    for b in (0,1):
        for left in GOOD:
            high, low = right_groups(b,left)
            for v in range(128):
                def available(group, reverse):
                    atoms = []
                    for z in group:
                        right_mass = floors.get((b,z,v),0)
                        if right_mass:
                            for u in range(128):
                                mass = right_mass*floors.get(((z>>2)&1,left,u),0)
                                if mass:
                                    atoms.append([(u^left).bit_count(),z,u,mass])
                    return sorted(atoms, key=lambda row: (-row[0] if reverse else row[0],row[1],row[2]))
                rich, poor = available(high,True), available(low,False)
                i = j = 0
                while i<len(rich) and j<len(poor) and rich[i][0] > poor[j][0]:
                    _, zh, uh, top = rich[i]
                    _, zl, ul, bottom = poor[j]
                    mass = min(top,bottom)
                    swaps.append((b,left,v,zh,zl,uh,ul,mass))
                    rich[i][3] -= mass
                    poor[j][3] -= mass
                    i += rich[i][3] == 0
                    j += poor[j][3] == 0
    return tuple(swaps)


def cost_changes(swaps):
    """Signed changes in the unnormalized pair-cost histogram, conditional on its next seam."""
    changed = defaultdict(lambda: [0]*7)
    for b,left,v,zh,zl,uh,ul,mass in swaps:
        high = (uh^left).bit_count() + (v^zh).bit_count()
        low = (ul^left).bit_count() + (v^zl).bit_count()
        assert (v^zh).bit_count() == (v^zl).bit_count()
        for right, direction in ((zh,1),(zl,-1)):
            row = changed[b,left,right]
            row[high] -= direction*mass
            row[low] += direction*mass
    return dict(changed)


FRACTIONS = ((F(5,16),F(1)), (F(7,32),F(2,3)))


@cache
def redirect_menu(h,decorated):
    outgoing = defaultdict(lambda: defaultdict(int))
    for b,l,v,zh,zl,uh,ul,mass in exchanges(h,decorated):
        outgoing[b,l,zh,uh,v][ul] += mass
        outgoing[b,l,zl,ul,v][uh] += mass
    return {key:(tuple(row),tuple(row.values())) for key,row in outgoing.items()}


class PairedFanoTransport(ReverseFanoTransport):
    """One allowed candidate on an even full ring, coupled to two desired words at a time."""

    def __init__(self, blocks, decorated=False):
        if not isinstance(blocks,int) or blocks < 2 or blocks % 2:
            raise ValueError("the paired ring requires a positive even number of blocks")
        super().__init__(blocks,decorated)
        self.changes = redirect_menu(self.target.h,decorated)
        self.amounts = FRACTIONS[decorated]

    def atom_bounds(self, i, anchor, b, y, x, precision):
        w,error = self.approximate_weights(precision,i,anchor,b,False)
        volume,_,policies = disintegrate(w,b)
        base = volume-(128*w[x] if x in IMPERFECT else 0)
        joint = base*arrival().joint[y].get(x,0)
        joint += sum(c*policy.joint.get(y,{}).get(x,0) for policy,c in policies)
        total = sum(w)
        lower = max(0,joint-10**6*error)/(total+128*error)
        upper = min(1,(joint+10**6*error)/total)
        return lower,upper

    def redirect(self, i, anchor, b, l, z, u, v, rng):
        options = self.changes.get((b,l,z,u,v))
        if options is None:
            return u
        choices,counts = options
        removed = self.amounts[b]*sum(counts)/SCALE**2

        def branch(precision):
            a = (z>>2)&1
            low1,high1 = self.atom_bounds(i,anchor,a,l,u,precision)
            low2,high2 = self.atom_bounds(i+1,anchor,b,z,v,precision)
            low,high = low1*low2,high1*high2
            return (False,True), ((low+high)/2-removed,removed), (high-low)/2

        if choose_enclosed(branch,self.target.first_precision,rng):
            return choices[weighted_index(counts,rng)]
        return u

    def coupled_blocks(self, rng):
        candidate,desired = super().coupled_blocks(rng)
        anchor = (desired[0]>>2)&1
        for i in range(4,self.target.blocks,2):
            b = (desired[(i+2)%self.target.blocks]>>2)&1
            candidate[i] = self.redirect(i,anchor,b,desired[i],desired[i+1],
                                         candidate[i],candidate[i+1],rng)
        return candidate,desired
