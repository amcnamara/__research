"""Flip favorable nonadjacent sites of an actual signed Gaussian clause assignment."""

from collections import Counter, defaultdict
from itertools import chain, permutations, product
from math import factorial
from random import Random, SystemRandom

from deterministic_local_hyperplanes_on_signed_clauses import _color_clause_supports, _integer_directions
from gaussian_witnesses_on_signed_ordinary_triples import (
    SignedShellFilter, lift_named_word, loss, recover_printed_junctions,
)


def flip_gains(rows, word):
    """The exact old loss saved by toggling each used name individually."""
    gains = dict.fromkeys(word, 0)
    for row in rows:
        good = [abs(lit) for lit in row if word[abs(lit)] != (lit < 0)]
        if not good:
            for lit in row:
                gains[abs(lit)] += 1
        elif len(good) == 1:
            gains[good[0]] -= 1
    return gains


class GreedyClauseRepair:
    def __init__(self, rows, degree=None):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or any(len(row) != 3 or not all(row) or len(set(map(abs, row))) != 3
                                for row in self.rows):
            raise ValueError("expected a nonempty proper signed ternary source")
        counts = Counter(abs(lit) for row in self.rows for lit in row)
        self.degree = max(110, max(counts.values())) if degree is None else degree
        if self.degree < max(3, max(counts.values())):
            raise ValueError("the padding degree must cover all occurrence counts")
        self.deficits = {v: self.degree-d for v, d in counts.items()}
        self.neighbors = defaultdict(set)
        for row in self.rows:
            sites = set(map(abs, row))
            for v in sites:
                self.neighbors[v].update(sites-{v})

    def independent_sites(self, rng):
        # Draw the priorities on the real sites. Independent private vacancy
        # marks sum every absent regular branch exactly at continuous precision.
        q = 2*self.degree
        bits = 64+2*len(self.deficits).bit_length()+q.bit_length()
        denominator = 1 << (bits+1)
        candidates = []
        for v, missing in self.deficits.items():
            time = 2*rng.getrandbits(bits)+1
            if missing:
                mark = 2*rng.getrandbits(bits)+1
                power = 2*missing
                if mark**(q-3)*(denominator+(q-3)*time)**power > denominator**(q-3+power):
                    continue
            candidates.append((time, v))
        selected = set()
        for _, v in sorted(candidates):
            if selected.isdisjoint(self.neighbors[v]):
                selected.add(v)
        return selected

    def improve(self, word, selected):
        gains = flip_gains(self.rows, word)
        improved = word.copy()
        for v in selected:
            if gains[v] > 0:
                improved[v] ^= 1
        return improved

    def local_priority_orders(self, depth=20):
        """Finite order and availability choices preserving each local priority law."""
        balls = []
        for v in self.neighbors:
            seen, frontier = {v}, {v}
            for _ in range(depth):
                frontier = set().union(*(self.neighbors[w] for w in frontier))-seen
                if not frontier:
                    break
                seen.update(frontier)
            balls.append(tuple(seen))
        colors = _color_clause_supports(balls, {v:(v,) for v in self.neighbors})
        by_color = defaultdict(list)
        for v, color in colors.items():
            by_color[color].append(v)
        thresholds = [sorted({self.deficits[v] for v in by_color[c]}|{-1}, reverse=True)
                      for c in range(len(by_color))]
        for order in permutations(range(len(by_color))):
            for cutoff in product(*thresholds):
                selected = set()
                for c in order:
                    for v in by_color[c]:
                        if self.deficits[v] <= cutoff[c] and selected.isdisjoint(self.neighbors[v]):
                            selected.add(v)
                yield selected

    def deterministic(self, radius=128):
        """A fixed-degree finite search. The certified profile uses radius 128."""
        if self.degree > 110:
            return None
        shell = SignedShellFilter(self.rows, self.degree, radius)
        labels = {v:shell.coefficients(v) for v in shell.names}
        stars = [(v,*self.neighbors[v]) for v in shell.names]
        colors = _color_clause_supports(stars, labels)
        count = max(colors.values())+1
        forms = {v:[(colors[k],x) for k,x in row.items()] for v,row in labels.items()}
        height = max(abs(x) for row in forms.values() for _,x in row)
        bound = factorial(count+1)*height**count
        rng = Random(74439)
        quick = (tuple(rng.randrange(-63,64) for _ in range(count)) for _ in range(32))
        for direction in chain(((1,)*count,), quick, _integer_directions(count,bound)):
            fields = {v:sum(direction[c]*x for c,x in row) for v,row in forms.items()}
            if not all(fields.values()):
                continue
            raw = {v:int(value < 0) for v,value in fields.items()}
            for word in (raw,{v:1-b for v,b in raw.items()}):
                base = loss(self.rows, word)
                if 32*base < 3*len(self.rows):
                    return word
                gains = flip_gains(self.rows, word)
                total = sum(max(value,0) for value in gains.values())
                if 32*(2000*base-47*total) >= 6000*len(self.rows):
                    continue
                for sites in self.local_priority_orders():
                    saved = sum(max(gains[v],0) for v in sites)
                    if 32*(base-saved) < 3*len(self.rows):
                        result = self.improve(word, sites)
                        if loss(self.rows,result) != base-saved:
                            raise ArithmeticError("simultaneous flip score mismatch")
                        return result
        return None

    def passing(self, rng=None, attempts=16384):
        rng = SystemRandom() if rng is None else rng
        gaussian = SignedShellFilter(self.rows, self.degree, 128)
        for _ in range(attempts):
            raw = gaussian.draw(rng)
            sites = self.independent_sites(rng)
            # The filter may already return the better original orientation.
            # Scoring both repairs retains the guarantee for the unselected draw.
            for source in (raw, {v: 1-b for v, b in raw.items()}):
                word = self.improve(source, sites)
                if 32*loss(self.rows, word) < 3*len(self.rows):
                    return word
        return None


def passing_printed_word(printed, rng=None, attempts=16384, *, deterministic=False):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    repair = GreedyClauseRepair(rows)
    word = repair.deterministic() if deterministic else repair.passing(rng, attempts)
    if word is None:
        return None
    full = lift_named_word(rows, word, decorated)
    result = {abs(name): full[v] ^ (name < 0) for v, name in mapping.items()}
    if loss(printed, result) != loss(rows, word):
        raise ArithmeticError("the printed word failed its original loss identity")
    return result
