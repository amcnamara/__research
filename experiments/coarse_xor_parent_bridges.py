"""Exact physical XOR conditioning with positive corrections between distant parent sites."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt, prod

from known_parent_xor_gas import BITS, COLORS, WeightedGas
from passive_packet_perfect_sample import coin
from physical_xor_parent_law import ParentStage
from xor_output_pin_resets import PinnedOutputStage, from_observed_private_clauses


class CoarseReference:
    def __init__(self, path, spacing):
        if spacing < 1:
            raise ValueError("parent spacing must be positive")
        self.path = path
        self.pos = {v: i for i, v in enumerate(path.order)}
        self.pinned = {self.pos[v]: x for v, x in path.pins.items()}
        self.zeros, self.products = [0], [F(1)]
        for r in path.active_odds:
            alpha = (1-r)/(1+r)
            self.zeros.append(self.zeros[-1]+int(not alpha))
            self.products.append(self.products[-1]*(alpha or 1))
        anchors = []
        free_run = 0
        for i in range(len(path.order)):
            if i in self.pinned:
                anchors.append(i)
                free_run = 0
            else:
                if free_run % spacing == 0:
                    anchors.append(i)
                free_run += 1
        self.anchors = tuple(anchors)
        self.spans = list(zip(anchors, anchors[1:]))
        if anchors[-1] < len(path.order)-1:
            self.spans.append((anchors[-1], None))
        self.anchor_weights = {i: [int(i not in self.pinned or x == self.pinned[i]) for x in BITS] for i in anchors}
        self.marks = []
        self.parents_of = {i: (i,) for i in anchors}
        self.interior_of = {}
        scalar = F(1,2)
        for j, (left, right) in enumerate(self.spans):
            stop = len(path.order) if right is None else right
            for i in range(left+1, stop):
                self.parents_of[i] = (left,) if right is None else (left, right)
                self.interior_of[i] = j
            if right is None:
                continue
            if left in self.pinned and right in self.pinned:
                scalar *= self.transition(left, right, self.pinned[left], self.pinned[right])
            elif left in self.pinned or right in self.pinned:
                fixed, free = (left,right) if left in self.pinned else (right,left)
                for x in BITS:
                    self.anchor_weights[free][x] *= self.transition(left, right, x, self.pinned[fixed])
            else:
                alpha = self.alpha(left, right)
                scalar *= (1-abs(alpha))/2
                if alpha:
                    self.marks.append((left, right, int(alpha < 0), 2*abs(alpha)/(1-abs(alpha))))
        unmarked = scalar*prod(sum(w) for w in self.anchor_weights.values())
        pinned_probability = path.partition(1)/(2*prod(1+r for r in path.active_odds))
        self.active_reference_ratio = unmarked/pinned_probability

    def alpha(self, left, right):
        if self.zeros[left] != self.zeros[right]:
            return F(0)
        return self.products[right]/self.products[left]

    def transition(self, left, right, x, y):
        return (1+(1 if x == y else -1)*self.alpha(left,right))/2

    def needed(self, parent_ids):
        indices = [self.pos[v] for v in parent_ids]
        anchors = {a for i in indices for a in self.parents_of[i]}
        spans = {self.interior_of[i] for i in indices if i in self.interior_of}
        return anchors, spans

    def retain(self, parent_ids, word):
        anchors, spans = self.needed(parent_ids)
        indices = set(anchors)
        for j in spans:
            left, right = self.spans[j]
            indices.update(range(left+1, len(self.path.order) if right is None else right))
        return {self.path.order[i]: word[self.path.order[i]] for i in indices if i not in self.pinned}

    def probability(self, b, ids, bits):
        if not b:
            return self.path.probability(0, ids, bits)
        fixed = {self.pos[v]: x for v,x in zip(ids,bits)}
        if any(i in self.pinned and x != self.pinned[i] for i,x in fixed.items()):
            return F(0)
        anchors, spans = self.needed(ids)
        free = sorted(anchors - fixed.keys() - self.pinned.keys())
        result = F(0)
        for word in product(BITS, repeat=len(free)):
            values = self.pinned | fixed | dict(zip(free,word))
            mass = prod(F(self.anchor_weights[i][values[i]],sum(self.anchor_weights[i])) for i in anchors)
            for j in spans:
                a, z = self.spans[j]
                interior = sorted(i for i in fixed if self.interior_of.get(i) == j)
                chain = [a]+interior+([] if z is None else [z])
                mass *= prod(self.transition(i,k,values[i],values[k]) for i,k in zip(chain,chain[1:]))
                if z is not None:
                    mass /= self.transition(a,z,values[a],values[z])
            result += mass
        return result

    def fill(self, b, retained, rng):
        """Previously retained interiors include their endpoint anchors and their whole span."""
        path = self.path
        values = self.pinned | {self.pos[v]: x for v,x in retained.items()}
        if not b:
            p = path.penalty/(1+path.penalty)
            for i in range(len(path.order)):
                if i not in values:
                    values[i] = int(coin(p,rng))
        else:
            for i, weights in self.anchor_weights.items():
                if i not in values:
                    values[i] = int(coin(F(weights[1],sum(weights)),rng))
            for a, z in self.spans:
                stop = len(path.order) if z is None else z
                for i in range(a+1,stop):
                    if i in values:
                        continue
                    weights = [self.transition(i-1,i,values[i-1],x) for x in BITS]
                    if z is not None:
                        weights = [w*self.transition(i,z,x,values[z]) for x,w in enumerate(weights)]
                    values[i] = int(coin(F(weights[1],sum(weights)),rng))
        return {v: values[i] for i,v in enumerate(path.order)}


def selector_envelope(stage):
    if stage.base.n == 1:
        # The cap excludes every selector change in the one-selector literal controls.
        return min(stage.base.penalty, F(1,2**96))
    n = stage.base.n
    q = isqrt(n)
    if q*q != n or q < 8:
        raise ValueError("expected the original square selector multigraph")
    equalities = sum(len(stage.base.positions[g]) for g,group in enumerate(stage.base.groups) if group.kind == "equality")
    repeat = sum(len(stage.base.positions[g]) for g,scope in enumerate(stage.reads)
                 if stage.base.groups[g].kind == "parent" and scope == (0,))
    j, remainder = divmod(equalities, 2*repeat*(4*n-4*q))
    if remainder or j < 1:
        raise ValueError("the printed number of selector equalities has the wrong multiplicity")
    return stage.base.penalty**max(1, (2*j)//5-5)


class CoarsePathStage(PinnedOutputStage):
    """Physical chart with one additional possible positive mark per free-anchor interval."""

    def __init__(self, observed, spacing=None):
        super().__init__(observed.source, observed.observations)
        self.spacing = ceil(8/self.base.penalty**24) if spacing is None else spacing
        self.reference_path = CoarseReference(self.path, self.spacing)
        self.start_marks = self.base.n + len(self.base.letters)
        self.selector_rate = selector_envelope(self)
        self.mark_rate = max([min(self.theta,F(1,4096))]+[r for _,_,_,r in self.reference_path.marks])
        self.zones, self.owned = self.anchor_zones()

    def anchor_zones(self):
        ref = self.reference_path
        zones = defaultdict(set)
        owned = []
        for v, raw in enumerate(self.by_vertex):
            owners, _ = ref.needed(raw)
            owned.append(owners)
            for a in owners:
                zones[a].add(v)
        for j, (a, z, _, _) in enumerate(ref.marks):
            owned.append({a,z})
            zones[a].add(self.start_marks+j)
            zones[z].add(self.start_marks+j)
        return zones, owned

    def port(self, v):
        initial = self.base.ports[v] if v < self.start_marks else frozenset()
        return initial.union(*(self.zones[i] for i in self.owned[v]))

    def reference(self, b):
        physical = super().reference(b)
        return physical*self.reference_path.active_reference_ratio if b else physical

    def components_data(self, b, component):
        physical = frozenset(v for v in component if v < self.start_marks)
        tau, opened, groups, direct, lefts = ParentStage.local(self,b,physical)
        marks = [self.reference_path.marks[v-self.start_marks] for v in component if v >= self.start_marks]
        order = self.path.order
        required = set(direct) | {order[i] for a,z,_,_ in marks for i in (a,z)}
        return tau, opened, groups, sorted(required), lefts, marks

    def activity(self, b, component):
        if 2*sum(v < self.base.n for v in component) > self.base.n:
            return F(0)
        tau, opened, groups, parents, lefts, marks = self.components_data(b,component)
        if marks and not b:
            return F(0)
        total = F(0)
        order = self.path.order
        for bits in product(BITS, repeat=len(parents)):
            h = self.pins | dict(zip(parents,bits))
            if any((h[order[a]] ^ h[order[z]]) != parity for a,z,parity,_ in marks):
                continue
            mass = self.reference_path.probability(b,parents,bits)
            total += mass*sum(self.local_ratio(b,tau,groups,h,dict(zip(lefts,cs)),opened)
                              for cs in product(COLORS,repeat=len(lefts)))
        return total*self.theta**len(opened)*prod(r for _,_,_,r in marks)

    def trial(self, b, component, rng):
        defects = sum(v < self.base.n for v in component)
        if 2*defects > self.base.n:
            return None
        tau, opened, groups, parents, lefts, marks = self.components_data(b,component)
        if marks and not b:
            return None
        h = self.reference_path.fill(b,{},rng)
        order = self.path.order
        for a,z,parity,r in marks:
            if (h[order[a]] ^ h[order[z]]) != parity or not coin(r/self.mark_rate,rng):
                return None
        if not self.accept_physical_marks(b,tau,opened,groups,lefts,h,self.selector_rate**defects,rng):
            return None
        return self.reference_path.retain(parents,h)

    def gas(self, b):
        rates = ([self.selector_rate]*self.base.n + [self.theta]*len(self.base.letters)
                 + [self.mark_rate]*len(self.reference_path.marks))
        return WeightedGas([self.port(v) for v in range(len(rates))], rates,
                           lambda c: self.activity(b,c), lambda c,rng: self.trial(b,c,rng) is not None)

    def draw_chart(self, b, gas, rng):
        components = gas.sample(gas.host,rng)
        defects = sum(v < self.base.n for c in components for v in c)
        ones = self.base.n-defects if b else defects
        if b != int(2*ones > self.base.n):
            return None
        retained = {}
        for c in components:
            record = self.trial(b,c,rng)
            while record is None:
                record = self.trial(b,c,rng)
            assert retained.keys().isdisjoint(record.keys())
            retained.update(record)
        full = self.reference_path.fill(b,retained,rng)
        return tuple(full[i] for i in range(self.count))

    def with_parent_pins(self, extra):
        return CoarsePathStage(super().with_parent_pins(extra),self.spacing)


def from_coarse_private_clauses(clauses, spacer, demand_after, output_pins, parent_pins=None,
                                demand_step=None, spacing=None):
    body = from_observed_private_clauses(clauses,spacer,demand_after,output_pins,parent_pins,demand_step)
    return replace(body,stage=CoarsePathStage(body.stage,spacing))
