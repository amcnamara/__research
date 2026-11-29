"""Remove uniform translation periods of explicit digit tables and lift every original rank."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from random import SystemRandom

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


def _block_options(group, rows, indices):
    options = []
    for digits in product(range(4),repeat=len(indices)):
        word = value = 0
        for i,d in zip(indices,digits):
            word |= d << (2*i)
            value = group.multiply(value,rows[i][d])
        options.append(_Option(word,value))
    return options


def _checked_rows(group, rows, target):
    rows = tuple(tuple(row) for row in rows)
    if type(target) is not int or not 0 <= target < group.N or any(
            len(row) != 4 or any(type(x) is not int or not 0 <= x < group.N for x in row)
            for row in rows):
        raise ValueError("each row needs four packed residues in the same finite group")
    return rows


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


class _QuotientRanks:
    def __init__(self, group, subgroup, options, target):
        self.group = group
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
            raise ValueError("rank outside the quotient residue fiber")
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
        return word,total


class PeriodicResidueLaw:
    """Rows give four packed (Z/4)^g values. Optional fixed blocks partition row indices."""

    def __init__(self, dimension, rows, target, *, blocks=None):
        self.group = group = QuaternaryGroup(dimension)
        self.rows = _checked_rows(group,rows,target)
        self.target = target
        self.blocks = ([(j,) for j in range(len(self.rows))] if blocks is None
                       else [tuple(block) for block in blocks])
        if (any(not b for b in self.blocks)
                or sorted(i for b in self.blocks for i in b) != list(range(len(self.rows)))):
            raise ValueError("blocks must be a partition of all four-digit factors")
        options = []
        masks = []
        for block in self.blocks:
            mask = sum(3 << (2*i) for i in block)
            masks.append(mask)
            options.append(_block_options(group,self.rows,block))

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
        self.quotient = _QuotientRanks(group,subgroup,options,target)
        self.quotient_size = self.quotient.quotient_size
        self.count = self.quotient.count

    def unrank(self, rank):
        group = self.group
        word,total = self.quotient.unrank(rank)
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


class OverlappingResidueLaw:
    """Count and sample using periods from all subsets of at most a fixed number of rows."""

    def __init__(self, dimension, rows, target, *, max_block=2):
        self.group = group = QuaternaryGroup(dimension)
        self.rows = _checked_rows(group,rows,target)
        self.target = target
        if type(max_block) is not int or max_block < 1:
            raise ValueError("positive block size required")
        singletons = [_block_options(group,self.rows,(i,)) for i in range(len(self.rows))]
        subgroup = QuaternarySubgroup(group)
        self.steps = []
        while True:
            active = [i for i,row in enumerate(self.rows) if any(
                not subgroup.contains(group.subtract(x,row[0])) for x in row[1:]
            )]
            found = False
            for size in range(1,min(max_block,len(active))+1):
                for block in combinations(active,size):
                    local = singletons[block[0]] if size == 1 else _block_options(group,self.rows,block)
                    split = _split(subgroup,local)
                    if split is None:
                        continue
                    period,_,orbits = split
                    by_word = {opt.word: (opt.value,alternatives) for alternatives in orbits.values()
                               for opt in alternatives}
                    mask = sum(3 << (2*i) for i in block)
                    self.steps.append((subgroup,mask,by_word))
                    subgroup = _enlarge(subgroup,period)
                    found = True
                    break
                if found:
                    break
            if not found:
                break
        self.subgroup = subgroup
        self.quotient = _QuotientRanks(group,subgroup,singletons,target)
        self.quotient_size = self.quotient.quotient_size
        self.count,remainder = divmod(self.quotient.count,subgroup.size)
        if remainder:
            raise AssertionError("overlapping repairs must have equal preimage counts")

    def repair_rank(self, quotient_rank):
        """Every true word has exactly |H| preimages among these quotient ranks."""
        group = self.group
        word,total = self.quotient.unrank(quotient_rank)
        for old,mask,by_word in reversed(self.steps):
            previous,alternatives = by_word[word & mask]
            outside = group.subtract(total,previous)
            for opt in alternatives:
                candidate = group.multiply(outside,opt.value)
                if old.contains(group.subtract(self.target,candidate)):
                    word,total = (word & ~mask) | opt.word,candidate
                    break
            else:
                raise AssertionError("no original block word matched the finer residue")
        if total != self.target:
            raise AssertionError("overlapping repairs missed the original target")
        return tuple((word >> (2*i))&3 for i in range(len(self.rows)))

    def draw(self, rng):
        if not self.count:
            raise ValueError("the system has zero original words")
        return self.repair_rank(rng.randrange(self.quotient.count))


class OverlappingForestLaw(AlignedForestSource):
    """A deterministic first word plus full uniform named and physical sampling."""

    def __init__(self, rows, *, names=None, max_block=2):
        super().__init__(rows,names=names)
        group = QuaternaryGroup(len(self.roots))
        vectors = [[group.pack(v) for v in row] for row in self.contributions]
        self.residual = OverlappingResidueLaw(len(self.roots),vectors,group.pack(self.target),
                                             max_block=max_block)
        self.count = self.residual.count << len(self.padding)

    def _lift(self, digits, padding):
        values = self._finish(zip(self.free,digits,strict=True),self.order,self.pivot)
        return named_digit_word(self.registers,self.tables,self.padding,values,padding)

    def witness(self, *, excluded=()):
        if not self.count:
            return None
        first = self._lift(self.residual.repair_rank(0),0)
        known = {w for w in excluded if type(w) is int and 0 <= w < 1 << self.names}
        if first not in known:
            return first
        if len(known) >= self.count:
            from adaptive_implication_pins import satisfies
            valid = sum(satisfies(w,self.rows) for w in known)
            if valid == self.count:
                return None
        while True:
            word = self.draw()
            if word not in known:
                return word

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self._lift(self.residual.draw(rng),rng.getrandbits(len(self.padding)))
