"""Acquire signed bank coordinates and repair an actual named SAT word at its exact measured parities."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

from canceling_unobserved_star_components_in_activity_polynomials import indices
from implication_pair_selection import solve_binary
from repairing_named_parity_fibers_at_the_original_sat_verifier import NativeParityRepair
from synthesizing_pauli_clause_updates import binary_system, parity


HALF = (1 << 15) - 1


def price(left, right):
    vulnerable = left & right
    return min((vulnerable & HALF).bit_count(), (vulnerable >> 15).bit_count())


@dataclass
class ScoredRepair:
    canonical: int
    physical: dict
    loss: int
    expected: Fraction
    coarse: Fraction
    stars: tuple
    selected: tuple


class ScrambledBankRepair:
    def __init__(self, native, addresses, centers, *, flipped=0, calibrate_except=()):
        self.named = NativeParityRepair(native, addresses, centers, flipped=flipped)
        self.native = native
        self.excluded = frozenset(calibrate_except)
        if not self.excluded <= set(range(len(native.rows))):
            raise ValueError("excluded calibration addresses must be original pivot indices")
        self.blocks = defaultdict(int)
        for j, v in self.named.group.items():
            self.blocks[v] |= 1 << j
        pos = {v:i for i,v in enumerate(native.sites)}
        by_pivot = defaultdict(list)
        for p,a,b in native.checks.model.rows:
            by_pivot[abs(p)].append((p<0,pos[abs(a)],a<0,pos[abs(b)],b<0))
        self.stars = []
        self.first = {}
        self.incident = defaultdict(list)
        equations = []
        count = len(pos)
        for k, (p, (u,v)) in enumerate(zip(native.checks.pivots, self.named.rosters, strict=True)):
            sides = ([],[])
            for bank,i,a,j,b in sorted(by_pivot[p]):
                if self.named.group[i] != u:
                    i,j,a,b = j,i,b,a
                sides[0].append((i,a))
                sides[1].append((j,b))
                if k not in self.excluded:
                    equations.append(((1<<i) | (1<<j) | (1<<(count+2*k+bank)), int(a^b)))
            for side,group in zip(sides,(u,v),strict=True):
                first = sum(1<<i for i,_ in side[:15])
                key = min(first,self.blocks[group]^first)
                if k not in self.excluded and self.first.setdefault(group,key) != key:
                    raise ValueError("the observed incident banks give different unordered partitions")
                self.incident[group].append(k)
            self.stars.append(((u,v),sides))
        if set(self.first)!=self.blocks.keys():
            raise ValueError("each group needs a surviving bank observation")
        solution,_ = binary_system(equations,count+2*len(self.stars))
        if solution is None:
            raise ValueError("the signed pair constants and site phases are inconsistent")
        self.gauge = solution & ((1 << count)-1)
        self.constants = solution >> count

    def menus(self, sample, *, coherent=False):
        menus = {}
        for v, block in self.blocks.items():
            if v not in self.named.free:
                menus[v] = {sample & block: 1 if coherent else 120}
                continue
            first = self.first[v]
            choices = Counter()
            for q in range(4):
                old = (self.gauge & block) ^ (first if q&1 else 0) ^ ((block^first) if q&2 else 0)
                if parity((sample^old)&block) == 0:
                    choices[old] += 1 if coherent else 30
                elif not coherent:
                    for i in indices(block):
                        choices[old^(1<<i)] += 1
            menus[v] = dict(choices)
        return menus

    @staticmethod
    def false_mask(rows, state):
        return sum(1<<j for j,(i,sign) in enumerate(rows) if ((state>>i)&1) != sign)

    def exact_bank_section(self, sample):
        """Find two unedited color choices meeting every free–free full-opposition demand, if feasible."""
        options = self.menus(sample,coherent=True)
        names = {v:i+1 for i,v in enumerate(sorted(self.named.free))}
        clauses = []
        for (u,v),(left,right) in self.stars:
            if u not in names or v not in names:
                continue
            for a,x in enumerate(options[u]):
                for b,y in enumerate(options[v]):
                    opp = self.false_mask(left,x) ^ self.false_mask(right,y)
                    if (opp&HALF)!=HALF and (opp>>15)!=HALF:
                        clauses.append(((-1 if a else 1)*names[u],(-1 if b else 1)*names[v]))
        assignment = solve_binary(len(names),clauses)
        if assignment is None:
            return None
        return (sample&self.named.fiber.pinned) | sum(tuple(options[v])[names[v] in assignment] for v in names)

    def repair(self, sampled_physical):
        sample = self.named.canonical(sampled_physical)
        menus = self.menus(sample)
        stars, expected = [], 0
        classes = [0,0,0]
        for nodes, sides in self.stars:
            u,v = nodes
            classes[int(u not in self.named.free)+int(v not in self.named.free)] += 1
            left,right = ({w:self.false_mask(rows,w) for w in menus[group]} for group,rows in zip(nodes,sides,strict=True))
            totals = ({w:0 for w in left},{w:0 for w in right})
            for x, mx in left.items():
                for y, my in right.items():
                    cost = price(mx,my)
                    totals[0][x] += menus[v][y]*cost
                    totals[1][y] += menus[u][x]*cost
            expected += sum(menus[u][x]*total for x,total in totals[0].items())
            stars.append((nodes,(left,right),totals))
        expected = Fraction(expected,120**2)
        coarse = Fraction(37*classes[0]+120*classes[1]+240*classes[2],16)
        for k in self.excluded:
            pinned = sum(v not in self.named.free for v in self.stars[k][0])
            coarse += (Fraction(203,16), Fraction(15,2), 0)[pinned]
        if expected>coarse:
            raise ArithmeticError("the exact received local masses exceed the bank bound")
        fixed = {v:sample&block for v,block in self.blocks.items() if v not in self.named.free}
        selections = []
        for v in sorted(self.named.free):
            potential = dict.fromkeys(menus[v],0)
            for k in self.incident[v]:
                nodes,masks,totals = stars[k]
                side = nodes.index(v)
                other = nodes[1-side]
                if other in fixed:
                    m = masks[1-side][fixed[other]]
                    for x in potential:
                        potential[x] += 120*price(masks[side][x],m)
                else:
                    for x in potential:
                        potential[x] += totals[side][x]
            fixed[v] = min(potential,key=lambda x:(potential[x],((x^sample)&self.blocks[v]).bit_count(),x))
            selections.append((v,fixed[v],potential[fixed[v]]))
        result = sum(fixed.values())
        difference = sample^result
        if difference & self.named.fiber.pinned or any(parity(difference&block) for block in self.blocks.values()):
            raise ArithmeticError("the named pins or bundle parities changed")
        loss,physical = self.native.complete(result)
        if loss>expected:
            raise ArithmeticError("conditional choices exceeded their original exact mean")
        return ScoredRepair(result,physical,loss,expected,coarse,tuple(classes),tuple(selections))
