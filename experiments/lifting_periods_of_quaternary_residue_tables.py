"""Remove uniform translation periods of explicit digit tables and lift every original rank."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from learning_quaternary_witness_codes import QuaternaryGroup, QuaternarySubgroup
from sampling_closed_quaternary_additions import named_digit_word
from solving_one_quaternary_tree_with_shared_leaf_labels import AlignedForestSource


@dataclass(frozen=True)
class _Option:
    word: int
    value: int


def _enlarge(old, generator):
    new = QuaternarySubgroup(old.group)
    new.lifts = old.lifts.copy()
    new.even = old.even.copy()
    new.insert(generator)
    return new


def _split(old, options):
    group = old.group
    buckets = defaultdict(list)
    for option in options:
        buckets[old.normal_form(option.value)].append(option)
    first = next(iter(buckets))
    for point in buckets:
        period = old.normal_form(group.subtract(point,first))
        if not period:
            continue
        shifted = {value: old.normal_form(group.multiply(value,period)) for value in buckets}
        if any(other not in buckets or len(buckets[value]) != len(buckets[other])
               for value,other in shifted.items()):
            continue
        remaining = set(buckets)
        representatives, previous = [], {}
        while remaining:
            origin = min(remaining)
            orbit = [origin]
            following = shifted[origin]
            while following != origin:
                orbit.append(following)
                following = shifted[following]
            remaining.difference_update(orbit)
            for choices in zip(*(buckets[x] for x in orbit), strict=True):
                rep = choices[0]
                representatives.append(rep)
                previous[rep.word] = choices
        return period, representatives, previous
    return None


class PeriodicResidueLaw:
    """Rows give four packed (Z/4)^g values. Optional fixed blocks partition row indices."""

    def __init__(self, dimension, rows, target, *, blocks=None):
        self.group = group = QuaternaryGroup(dimension)
        self.rows = tuple(tuple(row) for row in rows)
        self.target = target
        if type(target) is not int or not 0 <= target < group.N or any(
                len(row) != 4 or any(type(x) is not int or not 0 <= x < group.N for x in row)
                for row in self.rows):
            raise ValueError("each row needs four packed residues in the same finite group")
        self.blocks = ([tuple([j]) for j in range(len(self.rows))] if blocks is None
                       else [tuple(block) for block in blocks])
        if (any(not b for b in self.blocks)
                or sorted(i for b in self.blocks for i in b) != list(range(len(self.rows)))):
            raise ValueError("blocks must be a partition of all four-digit factors")
        options = []
        masks = []
        for block in self.blocks:
            mask = sum(3 << (2*i) for i in block)
            masks.append(mask)
            local = []
            for digits in product(range(4),repeat=len(block)):
                word = value = 0
                for i,d in zip(block,digits):
                    word |= d << (2*i)
                    value = group.multiply(value,self.rows[i][d])
                local.append(_Option(word,value))
            options.append(local)

        subgroup = QuaternarySubgroup(group)
        self.steps = []
        while True:
            for j,local in enumerate(options):
                split = _split(subgroup,local)
                if split is not None:
                    period,options[j],previous = split
                    self.steps.append((subgroup,masks[j],previous))
                    subgroup = _enlarge(subgroup,period)
                    break
            else:
                break
        self.subgroup = subgroup
        self.options = options
        differences = _enlarge(subgroup,0)
        baseline = 0
        deltas = []
        for local in options:
            first = local[0].value
            baseline = group.multiply(baseline,first)
            row = []
            for option in local:
                delta = subgroup.normal_form(group.subtract(option.value,first))
                differences.insert(delta)
                row.append(delta)
            deltas.append(row)
        self.quotient_size = differences.size // subgroup.size
        self.residue = subgroup.normal_form(group.subtract(target,baseline))
        self.deltas = deltas
        self.suffix = [{0:1}]
        if not differences.contains(self.residue):
            self.count = 0
            return
        for row in reversed(deltas):
            counts = defaultdict(int)
            for delta in row:
                for rem,n in self.suffix[-1].items():
                    key = subgroup.normal_form(group.multiply(delta,rem))
                    counts[key] += n
            self.suffix.append(dict(counts))
        self.suffix.reverse()
        self.count = self.suffix[0].get(self.residue,0)

    def unrank(self, rank):
        if type(rank) is not int or not 0 <= rank < self.count:
            raise ValueError("rank outside the original residue fiber")
        group = self.group
        residue = self.residue
        word = total = 0
        for i,(local,row) in enumerate(zip(self.options,self.deltas)):
            for option,delta in zip(local,row):
                rest = self.subgroup.normal_form(group.subtract(residue,delta))
                number = self.suffix[i+1].get(rest,0)
                if rank < number:
                    word |= option.word
                    total = group.multiply(total,option.value)
                    residue = rest
                    break
                rank -= number
            else:
                raise AssertionError("a positive quotient rank lost all its choices")
        for old,mask,previous in reversed(self.steps):
            alternatives = previous[word & mask]
            outside = group.subtract(total,alternatives[0].value)
            for option in alternatives:
                candidate = group.multiply(outside,option.value)
                if old.contains(group.subtract(self.target,candidate)):
                    word = (word & ~mask) | option.word
                    total = candidate
                    break
            else:
                raise AssertionError("the recorded period orbit failed to lift")
        if total != self.target:
            raise AssertionError("lift did not recover the original equation")
        return tuple((word >> (2*i))&3 for i in range(len(self.rows)))


class PeriodicForestLaw(AlignedForestSource):
    """Native full counts, draws and ranks without tabulating the full aligned-root space."""

    def __init__(self, rows, *, names=None, blocks=None):
        super().__init__(rows,names=names)
        group = QuaternaryGroup(len(self.roots))
        if blocks is not None:
            index = {e:i for i,e in enumerate(self.free)}
            try:
                blocks = [[index[e] for e in b] for b in blocks]
            except KeyError as exc:
                raise ValueError("blocks must name free received registers") from exc
        vectors = [[group.pack(v) for v in choices] for choices in self.contributions]
        self.residual = PeriodicResidueLaw(len(self.roots),vectors,group.pack(self.target),blocks=blocks)
        self.count = self.residual.count << len(self.padding)

    def unrank(self, rank):
        if type(rank) is not int or not 0 <= rank < self.count:
            raise ValueError("rank outside the original named fiber")
        rank,padding = divmod(rank,1 << len(self.padding))
        assigned = zip(self.free,self.residual.unrank(rank),strict=True)
        values = self._finish(assigned,self.order,self.pivot)
        return named_digit_word(self.registers,self.tables,self.padding,values,padding)
