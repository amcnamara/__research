"""Print the neutral physical SAT bit with signed work interactions at a prescribed spacer degree."""

import argparse
import json
import sys
from bisect import bisect_right
from fractions import Fraction as F
from math import ceil

from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing, prefix_index
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles, SiteRuns
from truncating_physical_cycle_scores import field_certificate


class ProtectedCutOrder:
    """All candidate control pairs have common labels. Only a one-position shift depends on each sign."""
    def __init__(self, code, ring, retained, controls=CONTROLS):
        self.code, self.ring, self.controls = code, ring, controls
        self.distance = retained+1
        ell = self.distance
        if (type(retained) is not int or retained < 1 or controls < 1 or ring.sites != code.width or
                ring.repeats < 4*controls or ring.repeats % (2*ell) or
                ring.equalities < ell*ring.work+2*ell+1):
            raise ValueError("the native work and identical-buffer inventory cannot shield all pairs")
        self.used = SiteRuns([(a,b-a) for a,b in code.coupled_intervals],1)
        self.blocks = 8*code.term_offsets[-1]*controls**2
        self.ordinary_at_sites = self.prefix(code.width)
        self.demand_after = ring.total-ell-1

    def prefix(self, site):
        c = self.controls
        return c*(self.ring.repeats*site-4*c*self.used.prefix(site))

    def ordinary(self, rank):
        ring, c = self.ring, self.controls
        if rank >= self.ordinary_at_sites:
            return ring.sites*c*ring.repeats+rank-self.ordinary_at_sites
        site = prefix_index(ring.sites,rank,self.prefix)
        start, end = self.prefix(site), self.prefix(site+1)
        copies = (end-start)//c
        control, repeat = divmod(rank-start,copies)
        return (site*c+control)*ring.repeats+ring.repeats-copies+repeat

    def macro(self, block):
        """Return the two original distinct-site controls and whether their separation shortens."""
        if block not in range(self.blocks):
            raise IndexError("unknown shielded control pair")
        code, a, c = self.code, self.ring.repeats, self.controls
        group, within = divmod(block,c*c)
        replica, kind = divmod(group,8)
        batch, mate = divmod(kind,2)
        calibration, sign = divmod(batch,2)
        term = bisect_right(code.term_offsets,replica)-1
        offset = 2*(replica-code.term_offsets[term])
        left, signed_right = code.term_ports[term]
        right = signed_right & ~1
        site = left+offset+mate
        other = right+offset+(mate ^ sign)
        i, j = divmod(within,c)
        original_left = (site*c+i)*a+batch*c+j
        original_right = (other*c+j)*a+batch*c+i
        if calibration:
            marked = term >= len(code.cut.edges)-code.cut.bonus and (mate ^ sign) == 1
        else:
            marked = sign == code.cut.edges[term][2]
        return original_left, original_right, marked

    def original(self, position, *, activate=True):
        ring, ell = self.ring, self.distance
        stride = ell+1
        if position not in range(ring.total):
            raise IndexError("unknown physical row")
        if position >= stride*ring.work:
            if position == self.demand_after:
                return ring.total-1
            return self.demand_after if position == ring.total-1 else position
        if position >= 2*stride*self.blocks:
            rank, slot = divmod(position-2*stride*self.blocks,stride)
            if slot == 0:
                return self.ordinary(rank)
            return ring.work+2*ell*self.blocks+ell*rank+slot-1
        block, slot = divmod(position,2*stride)
        left, right, marked = self.macro(block)
        split = ell if activate and marked else stride
        if slot == 0:
            return left
        if slot == split:
            return right
        return ring.work+2*ell*block+slot-1-int(slot > split)

    def row(self, position):
        return self.ring.row(self.original(position))

    def term_sign(self, term, row_at):
        """The zero-sign macro on the first replica uses its second work row exactly if sign zero is active."""
        if term not in range(len(self.code.cut.edges)):
            raise IndexError("unknown signed term")
        block = 8*self.code.term_offsets[term]*self.controls**2
        _, right, _ = self.macro(block)
        position = 2*(self.distance+1)*block+self.distance
        answer = tuple(row_at(position))
        on = self.ring.row(right)
        off = self.ring.row(self.ring.work+2*self.distance*block+self.distance-1)
        if on == off or answer not in (on,off):
            raise ValueError("expected the protected work control or its original equality letter")
        return int(answer == off)


def decision_strengths(retained, alpha, degree, coupling=None):
    """A rational all-size certificate at fixed work, equality and spacer parameters."""
    if type(degree) is not int or degree < 1:
        raise ValueError("the occurrence bound must be a positive integer")
    return strengths_for_site_budget(retained,alpha,100+12*degree,coupling)


def strengths_for_site_budget(retained, alpha, sites_per_clause, coupling=None):
    """Certify a physical gap when K <= sites_per_clause times the clause count and replication."""
    alpha = F(alpha)
    if type(retained) is not int or retained < 1 or sites_per_clause < 1 or not 0 < alpha <= 1:
        raise ValueError("use a positive retained degree, size bound and gap calibration")
    ell = retained+1
    a = 200000*ell
    j = 5*((max(190,2*ell+5)+4)//5) if coupling is None else coupling
    if type(j) is not int or j % 5 or j < 2*ell+5:
        raise ValueError("use a multiple of five with enough native equalities per work letter")
    while True:
        cert = field_certificate(retained,j,repeats=a)
        signal = cert['signal']
        per_site = cert['error']/6
        kappa = F(3,1024**j-1)
        if (cert['zeta'] < F(1,64) and cert['delta'] < F(1,64)
                and (a*(7+8*j)+1)*kappa < F(1,101) and 2*(a*(5+16*j)+1)*kappa < F(1,2)
                and (1+kappa)**2-1 < F(1,64*1024) and sites_per_clause*per_site <= alpha*signal/32):
            break
        if coupling is not None:
            raise ValueError("the finite physical error exceeds the signed gap at this coupling")
        j += 5
    replication = ceil(128/(alpha*signal))
    return dict(repeats=a,coupling=j,spacer=j,replication=replication,signal=signal,error=per_site)


def print_cut(clauses, alpha, degree, retained, *, replication=None, coupling=None):
    cut = GuardedCut(clauses,alpha,degree)
    bounds = decision_strengths(retained,alpha,degree,coupling)
    copies = bounds['replication'] if replication is None else replication
    code = NeutralCutCycles(cut,copies)
    ring = PrintedXorRing(code.width,bounds['repeats'],bounds['coupling'])
    return ProtectedCutOrder(code,ring,retained),bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retain',type=int,required=True)
    parser.add_argument('--alpha',default='1/16')
    parser.add_argument('--degree',type=int,required=True)
    parser.add_argument('--coupling',type=int)
    parser.add_argument('--replication',type=int)
    parser.add_argument('--row',action='append',type=int,default=[])
    parser.add_argument('--matchings',action='store_true')
    args = parser.parse_args()
    layout,bounds = print_cut(json.load(sys.stdin),F(args.alpha),args.degree,args.retain,
                              replication=args.replication,coupling=args.coupling)
    # Output contains exact native IDs whose decimal representation can exceed the default display limit.
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    code, ring = layout.code, layout.ring
    report = dict(retained=args.retain, sites=code.width, row_count=ring.total,
                  demand_after=layout.demand_after, spacer=bounds['spacer'], repeats=ring.repeats,
                  replication=code.replication, certified=code.replication >= bounds['replication'],
                  rows=[(i,layout.row(i)) for i in args.row])
    if args.matchings:
        report['opposed'] = (code.layers[0],[(pair,6) for pair,_ in code.layers[-1]])
    print(json.dumps(report))


if __name__ == '__main__':
    main()
