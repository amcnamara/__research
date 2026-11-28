"""Fresh maximum-weight NAE matching after a supplied consistent parity prefix."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from extending_opposed_pairs_at_three_occurrences import Split, source_loss
from fano_ternary_component_decoder import weighted_heads
from selecting_opposite_pairs_by_clause_matching import extend_heads
from signed_quotient_nae_lookahead import simplify


class Quotient:
    """Rows use (zero-based variable, negation bit), pairs use (row, position, position)."""

    def __init__(self, rows, pairs):
        self.rows = rows
        n = max(v for row in rows for v, _ in row)+1
        self.n = n
        self.pairs = tuple(pairs)
        self.used = {j for j, _, _ in self.pairs}
        if len(self.used) != len(self.pairs):
            raise ValueError("the prefix may select at most one pair per printed row")
        edges = [[] for _ in range(n)]
        for j, a, b in self.pairs:
            u, su = rows[j][a]
            v, sv = rows[j][b]
            parity = 1 ^ su ^ sv
            edges[u].append((v, parity))
            edges[v].append((u, parity))
        self.root, self.offset, self.groups = [-1]*n, [0]*n, []
        for v in range(n):
            if self.root[v] >= 0:
                continue
            index = len(self.groups)
            self.root[v] = index
            group, stack = [], [v]
            while stack:
                u = stack.pop()
                group.append(u)
                for w, parity in edges[u]:
                    bit = self.offset[u] ^ parity
                    if self.root[w] < 0:
                        self.root[w], self.offset[w] = index, bit
                        stack.append(w)
                    elif self.offset[w] != bit:
                        raise ValueError("inconsistent opposed literals")
            self.groups.append(group)
        self.rank = n-len(self.groups)
        self.degree = Counter(v for row in rows for v, _ in row)
        self.excess = sum(max(0, d-3) for d in self.degree.values())
        self.forced, self.live, self.quotient_rows = [], [], []
        for j, row in enumerate(rows):
            if j in self.used:
                continue
            core = simplify(2*self.root[v] + (s ^ self.offset[v]) for v, s in row)
            if core is None:
                continue
            if len(core) == 1:
                self.forced.append(j)
            else:
                self.live.append(j)
                self.quotient_rows.append(tuple((v//2, 1-2*(v % 2)) for v in core))

    def heads(self, prices):
        return weighted_heads(self.quotient_rows, [prices[j] for j in self.live])

    def compatible(self, word):
        for j, a, b in self.pairs:
            u, su = self.rows[j][a]
            v, sv = self.rows[j][b]
            if (((word >> u) ^ su ^ (word >> v) ^ sv) & 1) == 0:
                return False
        return True

    def repair(self, prices):
        """Return native word, forced cost, exact matched cost, and omitted weight.

        The small-instance backend in extend_heads enumerates simple cycles.
        The polynomial-time theorem uses even-directed-circuit detection there.
        """
        costs = [prices[j] for j in self.live]
        heads = self.heads(prices)
        active = sorted({v for row in self.quotient_rows for v, _ in row})
        mapping = {v: i for i, v in enumerate(active)}
        rows = [tuple((mapping[v], s) for v, s in row) for row in self.quotient_rows]
        matched = {mapping[v]: j for v, j in heads.items()}
        failed, _, roots = extend_heads(rows, costs, len(active), matched)
        bits = dict.fromkeys(range(len(self.groups)), 0)
        for v in active:
            bits[v] = int(roots[mapping[v]][1] < 0)
        word = sum((bits[r] ^ off) << i for i, (r, off) in enumerate(zip(self.root, self.offset)))
        assert self.compatible(word)
        covered = set(heads.values())
        return (word, sum(prices[j] for j in self.forced), sum(costs[i] for i in failed),
                sum(w for i, w in enumerate(costs) if i not in covered))

    def hall_controls(self):
        best = checked = 0
        for mask in product((0, 1), repeat=len(self.live)):
            chosen = {j for j, bit in zip(self.live, mask) if bit}
            roots = {self.root[v] for j in chosen for v, _ in self.rows[j]}
            sites = {v for r in roots for v in self.groups[r]}
            rank = len(sites)-len(roots)
            outside = sum(v in sites for j, row in enumerate(self.rows) if j not in chosen for v, _ in row)
            extra = sum(self.degree[v]-3 for v in sites)
            deficit = len(chosen)-len(roots)
            assert 3*deficit == rank + extra - (outside-2*rank)
            assert outside >= 2*rank
            inside_forced = sum(self.root[self.rows[j][0][0]] in roots for j in self.forced)
            assert 3*(deficit+inside_forced) <= rank + sum(max(0, self.degree[v]-3) for v in sites)
            best = max(best, deficit)
            checked += 1
        assert best == len(self.live)-len(self.heads([1]*len(self.rows)))
        assert 3*best <= self.rank+self.excess
        return checked


def native_cost(rows, costs, word):
    return sum(w for row, w in zip(rows, costs) if len({((word >> v) & 1)^s for v, s in row}) == 1)


def alternating(group):
    bins = [[entry for entry in group if entry[1] == s] for s in (0, 1)]
    turn = int(len(bins[1]) > len(bins[0]))
    while bins[0] and bins[1]:
        yield bins[turn].pop()
        turn ^= 1
    yield from bins[0]
    yield from bins[1]


def native(split):
    return [tuple((v, 0) for v in row) for row in split.prefix+split.suffix]


def proper_linear(rows):
    pairs = set()
    for row in rows:
        sites = [v for v, _ in row]
        assert len(set(sites)) == 3
        repeated = {tuple(sorted(pair)) for pair in combinations(sites, 2)}
        if pairs & repeated:
            return False
        pairs.update(repeated)
    return True


def random_controls():
    rng = Random(18629)
    prefixes = slots = atoms = layered = 0
    for _ in range(100):
        n = rng.randrange(4, 8)
        rows = [tuple((v, rng.randrange(2)) for v in rng.sample(range(n), 3)) for _ in range(rng.randrange(3, 9))]
        prices = [rng.randrange(1, 9) for _ in rows]
        seed = rng.randrange(1 << n)
        pairs = []
        for j, row in enumerate(rows):
            options = [(j, a, b) for a, b in combinations(range(3), 2)
                       if ((seed >> row[a][0]) ^ row[a][1] ^ (seed >> row[b][0]) ^ row[b][1]) & 1]
            if options and rng.randrange(3):
                pairs.append(rng.choice(options))
        for depth in range(len(pairs)+1):
            state = Quotient(rows, pairs[:depth])
            slots += state.hall_controls()
            word, fixed, matched, dropped = state.repair(prices)
            feasible = [w for w in range(1 << n) if state.compatible(w)]
            target = min(native_cost(rows, prices, w) for w in feasible)
            got = native_cost(rows, prices, word)
            assert fixed+matched <= target <= got <= fixed+matched+dropped and got <= target+dropped
            atoms += len(feasible)
            deficiency = len(state.live)-len(state.heads([1]*len(rows)))
            if proper_linear(rows):
                assert 2*(len(state.forced)+deficiency) <= state.rank+state.excess
            weight_layers = 0
            for threshold in range(1, max(prices)+1):
                selected = [r for r, j in zip(state.quotient_rows, state.live) if prices[j] >= threshold]
                weight_layers += len(selected)-len(weighted_heads(selected, [1]*len(selected)))
                layered += 1
            assert weight_layers == dropped
            native_best = min(source_loss(rows, w) for w in range(1 << n))
            merged = [c for c in state.groups if len(c)>1]
            excess = sum(max(state.degree[v]-3, 0) for c in merged for v in c)
            unit, _, _, _ = state.repair([1]*len(rows))
            assert source_loss(rows, unit) <= (native_best + (state.rank+3*len(merged)+excess)//2
                                                + (state.rank+state.excess)//3)
            prefixes += 1
    return prefixes, slots, atoms, layered


def split_controls():
    rng = Random(7101)
    histories = witnesses = 0
    for _ in range(50):
        old = [tuple((v, rng.randrange(2)) for v in (0, 1, 2)) for _ in range(rng.randrange(2, 6))]
        split = Split(old, alternating)
        rows = native(split)
        assert proper_linear(rows)
        pair_choices = []
        word = rng.randrange(1 << (split.core+len(split.links)))
        for j, row in enumerate(rows):
            options = [(j, a, b) for a, b in combinations(range(3), 2)
                       if ((word >> row[a][0]) ^ (word >> row[b][0])) & 1]
            if options:
                pair_choices.append(rng.choice(options))
        for stop in (0, len(pair_choices)//2, len(pair_choices)):
            state = Quotient(rows, pair_choices[:stop])
            unit = [1]*len(rows)
            d = len(state.live)-len(state.heads(unit))
            assert 3*(len(state.forced)+d) <= state.rank
            fword, f, l, charge = state.repair(unit)
            assert f+charge == len(state.forced)+d
            assert source_loss(rows, fword) <= f+l+charge <= state.rank//3
            weights = [rng.randrange(1, 10) for _ in rows]
            _, fw, lw, dw = state.repair(weights)
            heavy = sorted((weights[j] for j in state.forced+state.live if j >= len(split.prefix)), reverse=True)
            assert fw+lw+dw <= sum(heavy[:state.rank//3])
            witnesses += 2
            histories += 1
    return histories, witnesses


def triples(t, shifts):
    return [tuple((v, int(j % 2 != 0)) for v in (i, t+(i+j) % t, 2*t+(i+2*j) % t))
            for j in shifts for i in range(t)]


def verify_guard_only(old, depths):
    split = Split(old, alternating)
    rows = native(split)
    assert proper_linear(rows)
    results = []
    rng = Random(59)
    order = list(range(len(split.prefix)))
    rng.shuffle(order)
    for depth in depths:
        used = order[:len(order) if depth is None else depth]
        state = Quotient(rows, [(j, 0, 1) for j in used])
        assert state.excess == 0 and state.rank == len(used)
        work_degrees = Counter(state.root[v] for row in split.suffix for v in row)
        excess = sum(max(0, u-3) for u in work_degrees.values())
        word, forced, matched, d = state.repair([1]*len(rows))
        assert forced == matched == 0 and source_loss(rows, word) <= d <= excess//3
        results.append((state.rank, d, len(rows), source_loss(rows, word)))
    return results


def sharp_and_sparse():
    result = []
    for t in (2, 4, 6, 8):
        old = [tuple((v, (i+j+l) % 2) for v in (i, t+j, 2*t+l))
               for i, j, l in product(range(t), repeat=3)]
        row, = verify_guard_only(old, (None,))
        assert row[:2] == (3*t**3-3*t, t**3-3*t)
        result.append(row)
    sparse = []
    for t in (5, 7):
        old = triples(t, range(4))
        root, new = 0, 3*t
        for j in range(32*t):
            old.append(tuple((v, j % 2) for v in (root, new, new+1)))
            root, new = new+1, new+2
        assert proper_linear(old)
        results = verify_guard_only(old, (0, 3, None))
        assert results[-1][1] == t
        for _, charge, m, actual in results:
            assert actual <= charge <= t and charge < Fraction(m, 32)
        sparse.extend(results)
    return result, sparse


def obstructions():
    signed = [((u, 0), (v, 1), (7+j, 0)) for j, (u, v) in enumerate(zip((0, 5, 1, 4, 6, 2),
                                                                            (5, 1, 4, 6, 2, 3)))]
    signed += [tuple((v, 0) for v in row) for row in ((0, 1, 2), (0, 3, 4), (3, 5, 6))]
    assert proper_linear(signed)
    general = Quotient(signed, [(j, 0, 1) for j in range(6)])
    assert (general.rank, general.excess, len(general.forced), len(general.live)) == (6, 0, 3, 0)

    controls, dense = [], []
    for t, all_triples in ((5, False), (7, False), (11, False), (2, True), (4, True), (6, True), (8, True)):
        s = 3*t
        cycle = [((u, 0), ((u+1) % s, 1), (s+u, 0)) for u in range(s)]
        if all_triples:
            work = [tuple((v, (i+j+l) % 2) for v in (i, t+j, 2*t+l))
                    for i, j, l in product(range(t), repeat=3)]
        else:
            work = [tuple((v, int(j != 0)) for v in (i, t+(i+j) % t, 2*t+(i+2*j) % t))
                    for j in (0, 1, 2) for i in range(t)]
        forced = len(work)
        old = cycle+work
        split = Split(old, alternating)
        rows = native(split)
        guard_count = 3*forced+s
        assert len(split.prefix) == guard_count and len(rows) == 4*forced+2*s and proper_linear(rows)
        core = sum(1 << (t+i) for i in range(t))
        for u in range(s):
            core |= (1-((core >> u) & 1)) << (s+u)
        before = split.lift(core)
        assert source_loss(old, core) == source_loss(rows, before) == 0
        guards = [(j, 0, 1) for j in range(guard_count)]
        assert Quotient(rows, guards).compatible(before)
        state = Quotient(rows, guards+[(guard_count+j, 0, 1) for j in range(s)])
        word, f, l, d = state.repair([1]*len(rows))
        assert (f, l, d) == (forced, 0, 0) and state.rank == 3*forced+2*s-1
        assert source_loss(rows, word) == forced > Fraction(len(rows), 8)
        if all_triples:
            dense.append((f, state.rank))
        else:
            controls.append((s, len(rows)))
    return controls, dense


def intrinsic_cost():
    fano = [tuple(((i+d) % 7, 0) for d in (0, 1, 3)) for i in range(7)]
    seen = []
    for extra in ([], [((0, 0), (1, 0), (2, 0))]):
        split = Split(fano+extra)
        rows = native(split)
        state = Quotient(rows, [(j, 0, 1) for j in range(len(split.prefix))])
        weights = [1]*len(split.prefix)+[6]*7+[1]*len(extra)
        word, f, matched, omitted = state.repair(weights)
        assert (f, matched, omitted) == (0, 6, len(extra))
        assert native_cost(rows, weights, word) <= f+matched+omitted
        seen.append((matched, omitted))
    return seen


def split_fano_parent():
    rows = []
    for index in range(7):
        sites = [(index + offset) % 7 for offset in (0, 1, 3)]
        if index == 0:
            sites[0] = 7
        rows.append(tuple((site, 0) for site in sites))
    rows.append(((7, 0), (0, 1), (8, 0)))
    return rows


def rank_one_fano_control():
    rows = split_fano_parent()
    assert proper_linear(rows)
    assert max(sum(any(i == v for i, _ in row) for row in rows) for v in range(9)) == 3
    state = Quotient(rows, [(7, 0, 1)])
    losses = [source_loss(rows, word) for word in range(1 << state.n)]
    assert min(losses) == 0
    assert min(loss for word, loss in enumerate(losses) if state.compatible(word)) == 1
    word, forced, matched, omitted = state.repair([1] * len(rows))
    assert (state.rank, forced, matched, omitted) == (1, 0, 1, 0)
    assert state.compatible(word) and losses[word] == 1
    return len(losses)


def joined_fano_controls():
    motif = split_fano_parent()
    local = Quotient(motif, [(7, 0, 1)])
    local_words = range(1 << local.n)
    before = min(local_words, key=lambda w: source_loss(motif, w))
    after = min((w for w in local_words if local.compatible(w)),
                key=lambda w: source_loss(motif, w))
    results = []
    for count in range(1, 8):
        rows = []
        pairs = []
        owners = {}
        for j in range(count):
            base = 9 * j
            for i, row in enumerate(motif):
                if i < 7:
                    owners[len(rows)] = base + i
                else:
                    pairs.append((len(rows), 0, 1))
                rows.append(tuple((base + v, sign) for v, sign in row))
        for j in range(0, count - 2, 3):
            rows.append(tuple((9 * t + 7, 0) for t in range(j, j + 3)))
        for j in range(count - 1):
            fresh = 9 * count + j
            owners[len(rows)] = fresh
            rows.append(((9 * j + 8, 0), (9 * (j + 1) + 8, 0), (fresh, 0)))
        assert proper_linear(rows)
        assert max(sum(any(v == t for v, _ in row) for row in rows)
                   for t in range(10 * count - 1)) <= 3
        state = Quotient(rows, pairs)
        assert state.rank == count and not state.forced
        chosen = [state.root[v] for v in owners.values()]
        assert len(set(chosen)) == len(chosen) == len(state.heads([1] * len(rows)))
        for row, v in owners.items():
            assert state.root[v] in {state.root[t] for t, _ in rows[row]}
        for template, loss in ((before, 0), (after, count)):
            word = 0
            for j in range(count):
                block = template ^ (511 if j % 3 == 1 else 0)
                word |= block << (9 * j)
            for j in range(count - 1):
                helper = 1 - ((word >> (9 * j + 8)) & 1)
                word |= helper << (9 * count + j)
            assert source_loss(rows, word) == loss
            if loss:
                assert state.compatible(word)
        results.append((count, len(state.live) - len(chosen)))
    return results


if __name__ == "__main__":
    p, s, a, l = random_controls()
    print(f"{p} feasible general histories, {s} slot identities, {a} compatible literal words and {l} weight layers.")
    h, w = split_controls()
    print(f"{h} occurrence-split histories, {w} unit and weighted lifted certificates.")
    tight, sparse = sharp_and_sparse()
    print(f"Sharp rank/deficiency pairs {[(r, d) for r, d, _, _ in tight]}; {len(sparse)} sparse-excess passing words.")
    counts, dense = obstructions()
    print(f"Sharp linear price 3/6, forced/native counts {counts}, dense forced/rank pairs {dense}.")
    print(f"Intrinsic and omitted weights inside and outside a Hall obstruction: {intrinsic_cost()}.")
    print(f"Single independent choice on a linear satisfiable parent: {rank_one_fano_control()} native words.")
    print(f"Ranks and uncovered rows on the joined Fano controls: {joined_fano_controls()}.")
