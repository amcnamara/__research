"""Encode a gap-SAT switch in the row order using two matchings of bounded alternating cycle length."""

import argparse
import json
import sys
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing, chart_remainder
from sampler_cut_mixtures import mgg_edges
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles, RepeatedCutOrder


EQUALITY_REWARDS = 20
ANCHOR_REWARDS = 11


class DistributedCut:
    """Replace the common switch and anchor of each guarded clause by its own two bits."""
    def __init__(self, clauses, alpha, degree):
        base = GuardedCut(clauses, alpha, degree)
        m = self.m = base.m
        self.degree, self.bonus = degree, base.bonus
        self.side = 1+isqrt(m-1)
        self.q = self.side**2
        self.switches = range(1, self.q+1)
        self.anchors = range(self.q+1, self.q+m+1)
        self.old = range(self.q+m+1, self.q+4*m+1)
        self.variables = self.q+7*m
        self.source_names = base.source_names
        shift = self.old.start-3
        def remap(v, j):
            if v == base.switch:
                return self.switches[j]
            if v == base.anchor:
                return self.anchors[j]
            return v+shift
        self.helpers = [tuple(v+shift for v in items) for items in base.helpers]
        self.edges = []
        for j in range(m):
            self.edges.extend((remap(v, j), remap(w, j), t) for v, w, t in base.edges[12*j:12*j+12])
        self.edges.extend((self.switches[j], self.anchors[j], 1) for j in range(self.bonus))
        self.graph = mgg_edges(self.side)
        for i, j in self.graph:
            self.edges.extend([(self.switches[i], self.switches[j], 0)]*EQUALITY_REWARDS)

    def score(self, bits):
        return sum((bits[i] ^ bits[j]) == target for i, j, target in self.edges)

    def potential(self, bits, gamma):
        return gamma**2*self.score(bits)+gamma*ANCHOR_REWARDS*sum(1-bits[i] for i in self.anchors)

    def completion(self, old_values, switches, anchors):
        """Maximize the signed score over the three private helpers per old clause."""
        if (len(old_values), len(switches), len(anchors)) != (len(self.source_names), self.q, self.m):
            raise ValueError("supply all used old bits, all switch copies and all anchors")
        if any(b not in (0, 1) for values in (old_values, switches, anchors) for b in values):
            raise ValueError("expected Boolean values")
        bits = [0]*(self.variables+1)
        for names, values in ((self.old, old_values), (self.switches, switches), (self.anchors, anchors)):
            for i, value in zip(names, values):
                bits[i] = value
        for j, (d, p, q) in enumerate(self.helpers):
            edges = self.edges[12*j:12*j+12]
            def reward(triple):
                bits[d], bits[p], bits[q] = triple
                return sum((bits[i] ^ bits[k]) == t for i, k, t in edges)
            bits[d], bits[p], bits[q] = max(product((0, 1), repeat=3), key=reward)
        return tuple(bits)


def cycle_multiplier(degree):
    return 2*max(8*EQUALITY_REWARDS+3, 5+ANCHOR_REWARDS, 2*degree, 4)+6


class DistributedCycles(NeutralCutCycles):
    def __init__(self, cut, replication):
        r = replication
        if type(r) is not int or r < 1:
            raise ValueError("replication must be a positive integer")
        caps = ([8*EQUALITY_REWARDS+3]*cut.q + [5+ANCHOR_REWARDS]*cut.m
                + [2*cut.degree]*(3*cut.m) + [4]*(3*cut.m))
        sizes = (0, *(cap*r+3 for cap in caps))
        self._allocate(cut, r, sizes, [(v, ANCHOR_REWARDS) for v in cut.anchors])


def error_rates(repeats, coupling, spacer):
    """Upper bounds use lambda <= 2^-96. The local bound counts only zones of changed sites."""
    theta, zeta, global_error = chart_remainder(repeats, coupling, spacer)
    xi = F(1, 2**(96*(2*coupling//5-5)))
    local_error = 120*xi+12*zeta*(120*xi+1008*repeats*theta)
    eta = (repeats//CONTROLS)*GAIN*theta
    return eta, zeta, global_error, local_error


def certified_rounds(degree, alpha, repeats, coupling, spacer, accuracy_bits):
    """Return the clause replication R sufficient for first-bit error <= 2^-accuracy_bits."""
    alpha = F(alpha)
    if (not 0 < alpha <= F(1, 8) or degree < 1 or type(accuracy_bits) is not int or accuracy_bits < 1
            or repeats < 2*CONTROLS or (2559**repeats << 96) > 2560**repeats):
        raise ValueError("require a positive bounded gap, fixed admissible repetition and an accuracy in bits")
    eta, zeta, global_error, local_error = error_rates(repeats, coupling, spacer)
    cap = cycle_multiplier(degree)
    if zeta > F(1, 16) or 11*cap*global_error > eta*alpha/32 or cap*local_error > eta/4:
        raise ValueError("the printed strengths do not certify the required uniform and local margins")
    return ceil(128*(1+accuracy_bits)/(eta*alpha))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree', type=int, required=True)
    parser.add_argument('--alpha', default='1/16')
    parser.add_argument('--accuracy-bits', type=int, default=2)
    parser.add_argument('--replication', type=int, help='override all-size certification for a finite test')
    parser.add_argument('--repeat', type=int, default=200000)
    parser.add_argument('--coupling', type=int, default=190)
    parser.add_argument('--spacer', type=int, default=190)
    parser.add_argument('--row', action='append', type=int, default=[])
    parser.add_argument('--matchings', action='store_true', help='expand both complete observation lists')
    parser.add_argument('--fixed-body', action='store_true')
    args = parser.parse_args()
    alpha = F(args.alpha)
    cut = DistributedCut(json.load(sys.stdin), alpha, args.degree)
    r = args.replication
    if r is None:
        r = certified_rounds(args.degree, alpha, args.repeat, args.coupling, args.spacer, args.accuracy_bits)
    code = DistributedCycles(cut, r)
    ring = PrintedXorRing(code.width, args.repeat, args.coupling)
    order = RepeatedCutOrder(code, ring, args.fixed_body, rounds=args.repeat//CONTROLS)
    result = dict(path_sites=code.width, cycles=cut.variables, longest_cycle=2*max(code.sizes),
                  private_rows=ring.total, demand_after=ring.total-2, spacer=args.spacer,
                  rows=[(j, ring.row(order.original(j))) for j in args.row])
    if args.matchings:
        last = code.fixed_physical_order()[-1] if args.fixed_body else code.layers[-1]
        result['matchings'] = [code.layers[0], [(pair, 6) for pair, _ in last]]
    print(json.dumps(result))


if __name__ == "__main__":
    main()
