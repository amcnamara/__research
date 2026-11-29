"""Tight ordered-cutoff transports on dyadic groups of the two printed Fano cycles."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

from finite_edit_costs_on_the_thermal_fano_cycle import RATIO_ENDPOINTS, preferred_joint
from paired_cutoff_transports_on_the_fano_cycle import (
    FRACTIONS, SCALE, PairedFanoTransport, cost_changes, exchanges, local_floors)
from reverse_cutoff_transport_on_fano_blocks import GOOD, IMPERFECT, choose_enclosed


EPS = F(1,128)
UNITS = 96*SCALE**2


@cache
def pair_adjustments(h,decorated):
    changes = Counter()
    for b,l,v,high,low,top,bottom,n in exchanges(h,decorated):
        units = int(96*FRACTIONS[decorated][b])*n
        for z,u,sign in ((high,top,-1),(high,bottom,1),(low,bottom,-1),(low,top,1)):
            changes[b,l,z,u,v] += sign*units
    return dict(changes)


@cache
def preferred_pair_floors(h,decorated):
    per_target = defaultdict(list)
    for (b,y,x),n in local_floors(h,decorated).items():
        per_target[b,y].append((x,n))
    pairs = Counter(pair_adjustments(h,decorated))
    for b,l,z in product(range(2),GOOD,GOOD):
        for v,a in per_target[b,z]:
            for u,c in per_target[(z>>2)&1,l]:
                pairs[b,l,z,u,v] += 96*a*c
    assert all(n>=0 for n in pairs.values())
    return {key:n for key,n in pairs.items() if n}


def nominal_pair_means(h,decorated):
    ratio = F(sum(RATIO_ENDPOINTS[decorated]),2000)
    one = [preferred_joint(h,ratio,b) for b in range(2)]
    p,H = {},{}
    for b,y in product(range(2),GOOD):
        row = one[b][y]
        p[b,y] = sum(row.values())
        H[b,y] = sum((x^y).bit_count()*v for x,v in row.items())/p[b,y]
    corrections = cost_changes(exchanges(h,decorated))
    means = {}
    for b,l,z in product(range(2),GOOD,GOOD):
        a = (z>>2)&1
        change = sum(j*x for j,x in enumerate(corrections.get((b,l,z),())))
        k = FRACTIONS[decorated][b]*change/SCALE**2
        means[b,l,z] = H[b,z]+H[a,l]+k/(p[b,z]*p[a,l])
    return means


@cache
def signed_right_atoms(h,decorated):
    """Balance equal integer mass between distinct target pairs for each candidate and seam."""
    groups = defaultdict(list)
    means = nominal_pair_means(h,decorated)
    for (b,l,z,u,v),capacity in preferred_pair_floors(h,decorated).items():
        groups[b,(l>>2)&1,u,v].append([means[b,l,z],l,z,capacity])
    signed = Counter()
    for (b,_,u,v),records in groups.items():
        records.sort()
        lo,hi = 0,len(records)-1
        while lo<hi and records[lo][0]+F(1,256)<records[hi][0]:
            _,l0,z0,n0 = records[lo]
            _,l1,z1,n1 = records[hi]
            transfer = min(n0,n1)
            signed[b,l1,z1,u,v] += transfer
            signed[b,l0,z0,u,v] -= transfer
            records[lo][3] -= transfer
            records[hi][3] -= transfer
            lo += records[lo][3]==0
            hi -= records[hi][3]==0
    return {key:n for key,n in signed.items() if n}


# External seam, common candidate, low and high target pairs in stationary mean cost.
WITNESSES = ((0,(123,127),(83,58),(58,116)),
             (1,(127,126),(58,58),(105,58)))
PADDING = 1


def edit_count(candidate,target):
    return sum((x^y).bit_count() for x,y in zip(candidate,target,strict=True))


def join_strength(half):
    return F(1,(1 << (half.bit_length()-1+12))*(3*half)**2)


class DyadicFanoTransport(PairedFanoTransport):
    """A single cutoff candidate with a selectable maximum group size of 2,4,8,... ."""

    def __init__(self,blocks,decorated=False,group=4):
        if not isinstance(group,int) or group<2 or group & (group-1):
            raise ValueError("the maximum group size must be a power of two of at least two")
        super().__init__(blocks,decorated)
        self.signed = signed_right_atoms(self.target.h,decorated)
        self.pair_changes = pair_adjustments(self.target.h,decorated)
        self.used_targets = {key[:3] for key in self.signed}
        self.group = group
        self.witness = WITNESSES[decorated]
        b,source,lo,hi = self.witness
        floors = preferred_pair_floors(self.target.h,decorated)
        self.witness_mass = F(min(floors[b,*y,*source] for y in (lo,hi)),UNITS)

    def from_pair(self,i,anchor,b,l,z,rng):
        a = (z>>2)&1
        v = z if z in IMPERFECT else self.ordinary_candidate(i+1,anchor,b,z,rng)
        u = l if l in IMPERFECT else self.ordinary_candidate(i,anchor,a,l,rng)
        return self.redirect(i,anchor,b,l,z,u,v,rng),v

    def pair_atom(self,i,anchor,b,l,z,u,v,precision):
        a = (z>>2)&1
        low,high = self.atom_bounds(i,anchor,a,l,u,precision)
        low2,high2 = self.atom_bounds(i+1,anchor,b,z,v,precision)
        shift = F(self.pair_changes.get((b,l,z,u,v),0),UNITS)
        return max(0,low*low2+shift),min(1,high*high2+shift)

    def accept_change(self,i,anchor,b,labels,source,change,envelope,rng):
        def coin(precision):
            low,high = self.pair_atom(i,anchor,b,*labels,*source,precision)
            mid = (low+high)/2
            return (True,False),(mid-change,(envelope-1)*mid+change),(high-low)/2
        return choose_enclosed(coin,self.target.first_precision,rng)

    def four_candidate(self,i,anchor,b,labels,rng):
        l,z,s,t = labels
        c = (s>>2)&1
        envelope = 1+6*EPS
        while True:
            left = self.from_pair(i,anchor,c,l,z,rng)
            right = self.from_pair(i+2,anchor,b,s,t,rng)
            if (b,s,t) not in self.used_targets:
                return (*left,*right)
            key = (b,s,t,*right)
            units = self.signed.get(key,0)
            if not units:
                if rng.randrange(envelope.numerator)<envelope.denominator:
                    return (*left,*right)
                continue
            second = self.from_pair(i,anchor,c,l,z,rng)
            d = (left[0]^l).bit_count()+(left[1]^z).bit_count()
            d2 = (second[0]^l).bit_count()+(second[1]^z).bit_count()
            change = EPS*(d-d2)*F(units,UNITS)
            if self.accept_change(i+2,anchor,b,(s,t),right,change,envelope,rng):
                return (*left,*right)

    def chunk_candidate(self,i,anchor,b,labels,rng):
        size = len(labels)
        if size==2:
            return self.from_pair(i,anchor,b,*labels,rng)
        if size==4:
            return self.four_candidate(i,anchor,b,labels,rng)
        half = size//2
        left_labels,right_labels = labels[:half],labels[half:]
        c = (right_labels[0]>>2)&1
        seam,source,lo,hi = self.witness
        terminal = tuple(right_labels[-2:])
        active = (b==seam and terminal in (lo,hi)
                  and all(y==PADDING for y in right_labels[:-2]))
        strength = join_strength(half)
        envelope = 1+3*half*strength
        while True:
            left = self.chunk_candidate(i,anchor,c,left_labels,rng)
            right = self.chunk_candidate(i+half,anchor,b,right_labels,rng)
            if not active:
                return (*left,*right)
            if right[-2:]!=source:
                if rng.randrange(envelope.numerator)<envelope.denominator:
                    return (*left,*right)
                continue
            other = self.chunk_candidate(i,anchor,c,left_labels,rng)
            difference = edit_count(left,left_labels)-edit_count(other,left_labels)
            change = (1 if terminal==hi else -1)*strength*difference*self.witness_mass
            if self.accept_change(i+size-2,anchor,b,terminal,source,change,envelope,rng):
                return (*left,*right)

    def coupled_blocks(self,rng):
        target = self.target.sample_blocks(rng)
        anchor = (target[0]>>2)&1
        candidate = [rng.getrandbits(7) for _ in range(min(4,len(target)))]
        i = len(candidate)
        while i<len(target):
            size = min(self.group,1 << ((len(target)-i).bit_length()-1))
            b = (target[(i+size)%len(target)]>>2)&1
            candidate.extend(self.chunk_candidate(i,anchor,b,target[i:i+size],rng))
            i += size
        return candidate,target
