"""Cold native estimates from two successive positive rank-one fits to a private cycle."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from counted_boundaries_on_a_private_clause_cycle import BITS
from ordered_clause_packets_on_planar_faces import OrderedFaceLaw
from planar_face_spin_weights import (
    difference_values, lower_fourth_root, optimal_face_orders, reorder_spin_values, repair_face, spin_values)


@dataclass(frozen=True)
class PositiveFit:
    left: tuple
    right: tuple
    distortion: F
    optimal_fourth: F


def rank_one_fit(table, precision):
    """Fit a positive 2-by-2 table numbered row first, column second."""
    a, b, c, d = map(F, table)
    if min(a, b, c, d) <= 0:
        raise ValueError("a positive four-entry table is required")
    ratio = b*c/(a*d)
    if ratio == 1:
        return PositiveFit((a, c), (F(1), b/a), F(1), F(1))
    scale = lower_fourth_root(ratio, precision)
    fitted_a, fitted_b, fitted_c = a*scale, b/scale, c/scale
    fitted_d = fitted_b*fitted_c/fitted_a
    relative = (scale, 1/scale, fitted_d/d)
    return PositiveFit((fitted_a, fitted_c), (F(1), fitted_b/fitted_a),
                       max(max(relative), 1/min(relative)), max(ratio,1/ratio))


class JunctionStripLaw(OrderedFaceLaw):
    """Use the printed cyclic order; each unmarked packet is an exact separator."""

    def __init__(self, core_rows, packets, *, eighth_root=F(1,1 << 32), core_variables=None):
        packets = tuple(packets)
        if len(packets) < 2:
            raise ValueError("a private cycle needs at least two distinct state sites")
        self._load_source(core_rows, packets, eighth_root, core_variables)
        self.precision = 16 + len(packets).bit_length()
        self.halves, self.mark_weights = [], []
        self.link_distortion = self.junction_distortion = F(1)
        self.optimal_distortion_fourth = F(1)
        for link in self.sequence:
            fits = tuple(rank_one_fit(m, self.precision) for m in link.matrices)
            if not link.packet.edge and fits[0].optimal_fourth != 1:
                raise ValueError("an unmarked separator must have a rank-one native transfer")
            self.halves.append(fits)
            self.mark_weights.append([F(1)]*len(fits))
            self.link_distortion *= max(f.distortion for f in fits)
            self.optimal_distortion_fourth *= max(f.optimal_fourth for f in fits)

        self.junction_tables = []
        self.private_scalar = F(1)
        for i, current in enumerate(self.halves):
            previous = self.halves[i-1]
            table = tuple(sum(a*b for a, b in zip(left.right, right.left))
                          for left, right in product(previous,current))
            self.junction_tables.append(table)
            if len(table) == 4:
                fit = rank_one_fit(table, self.precision)
                self.junction_distortion *= fit.distortion
                self.optimal_distortion_fourth *= fit.optimal_fourth
                for b in BITS:
                    self.mark_weights[i-1][b] *= fit.left[b]
                    self.mark_weights[i][b] *= fit.right[b]
            elif len(table) == 2:
                destination = i if len(current) == 2 else i-1
                for b in BITS:
                    self.mark_weights[destination][b] *= table[b]
            else:
                self.private_scalar *= table[0]
        self.distortion = self.link_distortion*self.junction_distortion
        edge_weights = {tuple(sorted(link.packet.edge)): weights
                        for link, weights in zip(self.sequence,self.mark_weights) if link.packet.edge}
        self.folded_fields = [tuple(a*b for a,b in zip(pair,edge_weights.get(edge,(1,1))))
                              for edge,pair in zip(self.edges,self.fields)]

    def partition(self, pins=None):
        return self.private_scalar*self._spin_partition(self.spin_names, (), pins, self.folded_fields)

    def conditional_weight(self, differences):
        """Evaluate the estimated private weight at a complete ordered sequence of marks."""
        bits = iter(differences)
        end = object()
        result = self.private_scalar
        for link, weights in zip(self.sequence,self.mark_weights):
            if link.packet.edge:
                b = next(bits, None)
                if b not in BITS:
                    raise ValueError("supply one binary difference for each marked link")
                result *= weights[b]
        if next(bits, end) is not end:
            raise ValueError("too many marked differences")
        return result

    def strip_partition(self, groups, pins=None, *, per_link=False, optimize_embedding=False, flipped=()):
        """Explicitly keep h XOR x on cofacial paths. Return mass and distortion."""
        groups = tuple(groups)
        supplied = tuple(p for g in groups for p in (g.reset, *g.links))
        if supplied != tuple(link.packet for link in self.sequence):
            raise ValueError("the paths must cover the original packet cycle in order")
        sites = {p.left for p in supplied}
        flipped = set(flipped)
        if not flipped <= sites:
            raise ValueError("unknown state gauge")
        index = {p.left: i for i, p in enumerate(supplied)}
        factors = []
        disks = []
        distortion = F(1) if per_link else self.distortion
        for j, group in enumerate(groups):
            path, links = group.path, group.links
            if (group.reset.edge or not links or len(path) != len(links)+1
                    or len(set(path)) != len(path)):
                raise ValueError("a strip needs an exact reset and a simple path of marked edges")
            first = self.halves[index[group.reset.left]][0].right
            last = self.halves[index[groups[(j+1)%len(groups)].reset.left]][0].left
            if per_link:
                for h, x, message in ((links[0].left,path[0],first), (links[-1].right,path[-1],last)):
                    weights = tuple(message[a ^ (h in flipped)] for a in BITS)
                    factors.append(((h,x),spin_values(weights,2)))
            for k, packet in enumerate(links):
                x, y = path[k:k+2]
                if set(packet.edge) != {x,y}:
                    raise ValueError("a marked edge does not follow the supplied face")
                i = index[packet.left]
                if per_link:
                    matrices = self.sequence[i].matrices
                    values = [matrices[w >> 1 & 1][2*(w & 1)+(w >> 2)] for w in range(8)]
                else:
                    values = []
                    for w in range(8):
                        a, b, c = w & 1, w >> 1 & 1, w >> 2
                        weights = self.halves[i][b].left
                        if k == 0:
                            weights = tuple(v*z for v, z in zip(weights,first))
                        value = self.mark_weights[i][b] * weights[a]/sum(weights)
                        if k == len(links)-1:
                            value *= last[c]/sum(last)
                        values.append(value)
                mask = int(packet.left in flipped) + 4*int(packet.right in flipped)
                order = (packet.left, x, y, packet.right)
                table = spin_values(tuple(values[w ^ mask] for w in range(8)),4)
                if per_link:
                    disks.append((order,table))
                else:
                    factors.append((order,table))
        if per_link:
            orders = [scope for scope, _ in disks]
            if optimize_embedding:
                fixed_edges = (*self.edges, *(scope for scope, _ in factors))
                orders, _ = optimal_face_orders(fixed_edges, disks)
            for (scope, table), chosen in zip(disks,orders):
                table = reorder_spin_values(scope,table,chosen)
                repaired, price, _ = repair_face(difference_values(table),self.precision)
                distortion *= price
                factors.append((chosen,spin_values(repaired,4)))
        mass = self._spin_partition((*self.spin_names, *sorted(sites)), factors, pins)
        return mass, distortion
