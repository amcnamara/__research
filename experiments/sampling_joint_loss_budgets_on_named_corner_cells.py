"""Uniform pivot words at a shared original loss budget and exact global counts."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod

from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_named_pivots_with_positive_component_ceilings import PairedCornerCells, counts, weighted_index
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def optimal_split_counts(q):
    layers = [(16*comb(q, r)) << (15*q) for r in range(q+1)]
    for k in range(2, 5):
        coefficient = (-1)**(k+1)*4*comb(4, k)
        layers[0] += coefficient << ((18-3*k)*q)
        layers[q] += coefficient << ((20-5*k)*q)
    return tuple(layers)


def optimum_count(q):
    return sum(optimal_split_counts(q))


def near_count(q, slack):
    """Exact sublevel size for slack strictly below the intersection width."""
    if not 0 <= slack < q:
        raise ValueError("the shared-row/column intersection formula requires slack below q")
    if slack == 0:
        return optimum_count(q)
    total = 16*(1 << (16*q))*sum(counts(8*q)[:slack+1])
    for k in range(2, 5):
        for central, separate in ((6, 3), (4, 5)):
            common = (central-k)*q
            singles = counts(separate*q)
            cumul = [sum(singles[:i+1]) for i in range(slack+1)]
            intersection = 0
            for t in product(range(min(slack, q)+1), repeat=k):
                shared = sum(t)
                for u in range(1+min(common, slack-shared+min(t))):
                    ways = comb(common, u)*prod(comb(q, ti) for ti in t)
                    ways *= prod(cumul[slack-u-shared+ti] for ti in t)
                    intersection += ways
            free = (24-central-separate*k)*q
            total += (-1)**(k+1)*4*comb(4, k)*(intersection << free)
    return total


class CornerFrame:
    def __init__(self, source, i, j, q):
        self.q = q
        self.signs = source.names[i]
        self.a = [set(map(abs, group)) for group in source.profiles[i]]
        self.b = [set(map(abs, group)) for group in source.profiles[j]]
        self.dense = [[sorted(a & b) for b in self.b] for a in self.a]
        self.sparse = [sorted(a.difference(*self.b)) for a in self.a]

    def raw(self, active):
        return {p: int(s < 0) ^ int(p not in active) for p, s in self.signs.items()}

    def draw_sublevel(self, slack, rng):
        if type(slack) is not int or slack < 0:
            raise ValueError("the scaled slack must be a nonnegative integer")
        q = self.q
        weights = counts(8*q)[:slack+1]
        retries = 0
        while True:
            a, b = rng.choice(self.a), rng.choice(self.b)
            fixed = a ^ b
            active = (b-a) | {p for p in self.signs if p not in fixed and rng.randrange(2)}
            k = weighted_index(weights, rng)
            active.symmetric_difference_update(rng.sample(sorted(fixed), k))
            left = [len(group & active) for group in self.a]
            right = [len(group - active) for group in self.b]
            multiplicity = sum(x+y <= q+slack for x in left for y in right)
            if rng.randrange(multiplicity) == 0:
                return self.raw(active), retries
            retries += 1


class CellHistogram:
    """Count four labeled occupancy rows and backtrace an exact scaled cell cost."""
    def __init__(self, q):
        self.q = q
        self.base = 4*q+1
        self.options = []
        for neg in product(range(q+1), repeat=4):
            code = sum(v*self.base**i for i, v in enumerate(neg))
            dense_weight = prod(comb(q, v) for v in neg)
            for extra in range(2*q+1):
                positive = 4*q-sum(neg)+extra
                self.options.append((positive, code, neg, extra, dense_weight*comb(2*q, extra)))
        self.levels = [{(6*q, 0): 1}]
        for _ in range(4):
            following = Counter()
            for (minimum, code), count in self.levels[-1].items():
                for positive, increment, _, _, weight in self.options:
                    following[min(minimum, positive), code+increment] += count*weight
            self.levels.append(following)
        self.ends = defaultdict(list)
        self.counts = Counter()
        for (minimum, code), weight in self.levels[-1].items():
            cost = minimum+min(self.columns(code))
            self.ends[cost].append(((minimum, code), weight))
            self.counts[cost] += weight

    def columns(self, code):
        return tuple(code//(self.base**i) % self.base for i in range(4))

    def draw_level(self, frame, cost, rng):
        ends = self.ends[cost]
        minimum, code = ends[weighted_index([w for _, w in ends], rng)][0]
        active = set()
        for row in reversed(range(4)):
            options = []
            weights = []
            columns = self.columns(code)
            for positive, delta, neg, extra, mult in self.options:
                if positive < minimum or any(a > b for a, b in zip(neg, columns)):
                    continue
                possible = (range(minimum, 6*self.q+1) if positive == minimum else (minimum,))
                for previous in possible:
                    before = self.levels[row].get((previous, code-delta), 0)
                    if before:
                        options.append((previous, code-delta, neg, extra))
                        weights.append(mult*before)
            minimum, code, neg, extra = options[weighted_index(weights, rng)]
            for group, n in zip(frame.dense[row], neg):
                active.update(rng.sample(group, self.q-n))
            active.update(rng.sample(frame.sparse[row], extra))
        return frame.raw(active)


@cache
def histogram(q):
    return CellHistogram(q)


class JointCornerBudgets:
    def __init__(self, rows):
        self.source = PairedCornerCells(rows)
        self.frames = [CornerFrame(self.source, *cell) for cell in self.source.cells]
        self.half = len(self.source.members[self.source.cells[0][0]])
        self.minimum = self.half*sum(frame.q for frame in self.frames)
        self.free = sorted(self.source.model.pivots-set().union(*(f.signs for f in self.frames)))

    def draw_local(self, slacks, rng):
        slacks = tuple(slacks)
        if len(slacks) != len(self.frames):
            raise ValueError("supply one scaled slack per recognized cell")
        pivots = {p: rng.randrange(2) for p in self.free}
        total_retries = 0
        for frame, h in zip(self.frames, slacks):
            raw, retries = frame.draw_sublevel(h, rng)
            total_retries += retries
            pivots.update(raw)
        return self.source.complete(pivots, total_retries)

    def suffix_counts(self, cutoff):
        suffix = [None]*len(self.frames)+[{0: 1}]
        for i in reversed(range(len(self.frames))):
            table = Counter()
            for cost, ways in histogram(self.frames[i].q).counts.items():
                for other, count in suffix[i+1].items():
                    if cost+other <= cutoff:
                        table[cost+other] += ways*count
            suffix[i] = table
        return suffix

    def pivot_count(self, ordinary_ceiling):
        if type(ordinary_ceiling) is not int:
            raise ValueError("the ordinary loss budget must be integral")
        if ordinary_ceiling < self.minimum:
            return 0
        cutoff = ordinary_ceiling//self.half
        if cutoff == self.minimum//self.half:
            return prod(optimum_count(f.q) for f in self.frames) << len(self.free)
        return sum(self.suffix_counts(cutoff)[0].values()) << len(self.free)

    def draw(self, ordinary_ceiling, rng):
        if type(ordinary_ceiling) is not int or ordinary_ceiling < self.minimum:
            raise ValueError("the global ordinary ceiling must permit a pivot word")
        cutoff = ordinary_ceiling//self.half
        if cutoff == self.minimum//self.half:
            return self.draw_local([0]*len(self.frames), rng)
        suffix = self.suffix_counts(cutoff)
        totals = sorted(suffix[0])
        remaining = totals[weighted_index([suffix[0][s] for s in totals], rng)]
        pivots = {p: rng.randrange(2) for p in self.free}
        for i, frame in enumerate(self.frames):
            table = histogram(frame.q)
            options = sorted(table.counts)
            weights = [table.counts[k]*suffix[i+1].get(remaining-k, 0) for k in options]
            cost = options[weighted_index(weights, rng)]
            pivots.update(table.draw_level(frame, cost, rng))
            remaining -= cost
        return self.source.complete(pivots)


def native_joint_draw(printed, ordinary_ceiling, rng):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = JointCornerBudgets(rows).draw(ordinary_ceiling, rng)
    result.word = _physical_word(printed, rows, decorated, mapping, result.word, result.loss)
    return result
