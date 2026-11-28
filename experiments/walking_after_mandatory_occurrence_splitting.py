"""Project the actual padded-clause walk and check native transitions on split ternaries."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from anchored_independent_center_trap import zero_gauge
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from repairing_printed_failed_clauses import failed, walk
from sampling_a_random_clause_forest import padded_image
from two_block_raw_spin_search import loss


class SplitRows:
    """The binary consistency rows and their actual printed complementary pairs."""

    def __init__(self, base):
        if not base or any(not 1 <= len(r) <= 3 or len(set(map(abs, r))) != len(r)
                           or 0 in r for r in base):
            raise ValueError("expected proper source rows of width one to three")
        self.printed, self.effective, self.packet, self.fibers = padded_image(base)
        self.clones = sum(map(len, base))
        self.work_count = len(base)
        self.sites = max(abs(v) for r in self.printed for v in r)

    def projected(self, word):
        """Return unnormalized flip counts including the null padding outcome."""
        choices = Counter()
        bad = 0
        for r in self.effective:
            if failed(r, word):
                bad += 1
                choices.update(abs(v) for v in r)
                if len(r) < 3:
                    choices[None] += 3-len(r)
        return bad, choices

    def physical_choices(self, word):
        choices = Counter()
        failed_packets = []
        for j, r in enumerate(self.printed):
            if failed(r, word):
                failed_packets.append(self.packet[j])
                choices.update(abs(v) if abs(v) <= self.clones else None for v in r)
        assert len(set(failed_packets)) == len(failed_packets)
        return len(failed_packets), choices

    def check_coupling(self, rng, steps):
        """Match every random row/port index to the literal gauged printed step."""
        gauge, signed, _, _ = zero_gauge(self.printed)
        full = [0]*self.sites
        clones = [gauge[i+1] for i in range(self.clones)]
        changes = Counter()
        for _ in range(steps):
            bad = [j for j, r in enumerate(self.effective) if failed(r, clones)]
            physical = [i for i, r in enumerate(signed) if failed(r, full)]
            assert [self.packet[i] for i in physical] == bad
            if not bad:
                break
            rank, slot = rng.randrange(len(bad)), rng.randrange(3)
            row = self.effective[bad[rank]]
            literal = abs(signed[physical[rank]][slot])
            full[literal-1] ^= 1
            if slot < len(row):
                assert literal == abs(row[slot])
                clones[literal-1] ^= 1
            else:
                assert literal > self.clones
            assert all(x == (full[i]^gauge[i+1]) for i, x in enumerate(clones))
            change = loss(clones, self.effective)-len(bad)
            changes[change] += 1
        return changes


def elementary_controls():
    configurations = transitions = 0
    # One, two and three doubly occurring variables, with both possible sign relations.
    for shared in (1, 2, 3):
        for signs in product((-1, 1), repeat=shared):
            second = [signs[j]*(j+1) if j < shared else j+4 for j in range(3)]
            model = SplitRows([(1, -2, 3), tuple(second)])
            for w in product(range(2), repeat=model.sites):
                f, moves = model.projected(w)
                assert (f, moves) == model.physical_choices(w)
                for v, count in moves.items():
                    if v is not None:
                        after = list(w)
                        after[v-1] ^= 1
                        assert loss(after, model.effective) <= f
                    transitions += count
                configurations += 1
    return configurations, transitions


def cubic_source(k, rng):
    """Two signed rings and a perfect matching with every variable used twice."""
    if k < 3:
        raise ValueError("need at least three vertices on each ring")
    rows = [[] for _ in range(2*k)]
    edges = [(offset+i, offset+(i+1) % k) for offset in (0, k) for i in range(k)]
    edges.extend((i, k+i) for i in range(k))
    for v, (i, j) in enumerate(edges, 1):
        rows[i].append(rng.choice((-v, v)))
        rows[j].append(rng.choice((-v, v)))
    return [tuple(r) for r in rows]


def bridged_source(blocks, rng):
    """Cubic blocks in a path, with an actual bridge between each pair of blocks."""
    edges, previous, size = [], None, 0
    for b in range(blocks):
        clique = list(range(size, size+4))
        size += 4
        joins = {}
        for pair, needed in (((0, 1), b > 0), ((2, 3), b+1 < blocks)):
            if needed:
                joins[pair] = size
                size += 1
        for i in range(4):
            for j in range(i+1, 4):
                if (i, j) in joins:
                    v = joins[i, j]
                    edges.extend(((clique[i], v), (v, clique[j])))
                else:
                    edges.append((clique[i], clique[j]))
        if previous is not None:
            edges.append((previous, joins[0, 1]))
        previous = joins.get((2, 3))
    rows = [[] for _ in range(size)]
    for v, (i, j) in enumerate(edges, 1):
        rows[i].append(rng.choice((-v, v)))
        rows[j].append(rng.choice((-v, v)))
    assert all(len(r) == 3 for r in rows)
    return [tuple(r) for r in rows]


def exact_hitting(model, threshold=1):
    states = [w for w in product(range(2), repeat=model.clones)
              if loss(w, model.effective) >= threshold]
    index = {w: i for i, w in enumerate(states)}
    n = len(states)
    system = [[F(0)]*(n+1) for _ in states]
    for i, w in enumerate(states):
        f, moves = model.projected(w)
        system[i][i] = system[i][-1] = F(3*f)
        for site, count in moves.items():
            t = list(w)
            if site is not None:
                t[site-1] ^= 1
            if tuple(t) in index:
                system[i][index[tuple(t)]] -= count
    original = [r.copy() for r in system]
    for i in range(n):
        pivot = next(j for j in range(i, n) if system[j][i])
        system[i], system[pivot] = system[pivot], system[i]
        factor = system[i][i]
        system[i][i:] = [x/factor for x in system[i][i:]]
        for j in range(n):
            if j != i and system[j][i]:
                factor = system[j][i]
                system[j][i:] = [a-factor*b for a, b in zip(system[j][i:], system[i][i:])]
    times = [row[-1] for row in system]
    assert min(times) > 0
    assert all(sum(a*t for a, t in zip(row[:-1], times)) == row[-1] for row in original)
    return n, max(times)


def balanced_source(k):
    """Every complementary row pair is balanced by magnitudes 1, 1 and 2."""
    base = []
    for i in range(k):
        for jump in (1, 2):
            row = (i+1, (i+jump) % k+1, -(k+i+1))
            base.extend([row, tuple(-v for v in row)])
    return base


def balanced_certificate(k):
    model = SplitRows(balanced_source(k))
    weights = [0]*model.sites
    for i, fiber in model.fibers.items():
        for v in fiber:
            weights[v-1] = 1 if i <= k else 2
    for r in model.printed:
        assert sum(weights[abs(v)-1]*(1 if v > 0 else -1) for v in r) == 0
        assert sum(weights[abs(v)-1]**2 for v in r) >= 2
    assert sum(weights) == 4*model.work_count
    return model


def main():
    rng = Random(979723)
    configs, transitions = elementary_controls()
    print(f"{configs} full padded words, {transitions} literal choices with monotone loss")
    for base in (cubic_source(5, rng), cubic_source(24, rng), balanced_source(12)):
        model = SplitRows(base)
        changes = model.check_coupling(rng, 1500)
        if max(map(len, model.fibers.values())) <= 2:
            assert max(changes, default=0) <= 0
        gauge, signed, _, _ = zero_gauge(model.printed)
        word, f, steps = walk(signed, [0]*model.sites, 1, 100000, rng)
        assert loss(word, signed) == f == 0
        assert len(gauge) == model.sites
        print(f"{len(base)} original rows, {len(signed)} printed, {steps} flips to perfect")
    certificate = balanced_certificate(17)
    print(f"Balanced certificate on {len(certificate.printed)} mandatory-split rows")
    for k in (4, 16, 64):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        assert len(model.printed) == 7*model.work_count
        _, signed, _, _ = zero_gauge(model.printed)
        if k == 4:
            changes = model.check_coupling(rng, 800)
            assert changes[1] > 0
        for denominator in (32, 128):
            threshold = F(len(signed), denominator)
            word, f, steps = walk(signed, [0]*model.sites, threshold, 20*len(signed), rng)
            assert f == loss(word, signed)
            print(f"Paired input split to {len(signed)} rows, 1/{denominator} threshold, "
                  f"final loss {f} after {steps} flips")
    for base in ([(1, -2, 3), (-3, 4, -5)], bridged_source(12, rng)):
        model = SplitRows(base)
        _, rows, _, _ = zero_gauge(model.printed)
        result, f, flips = walk(rows, [0]*model.sites, 1, 100000, rng)
        assert loss(result, rows) == f == 0
        print(f"Single-port or bridged control on {len(rows)} rows solved in {flips} flips")
    for row in ((-1, -2, -3), (1, -2, -3), (1, 2, 3)):
        count, maximum = exact_hitting(SplitRows([(1, 2, 3), row]))
        print(f"{count} exact transient-state hitting equations, maximum {float(maximum):.6f}")
    for leaf, optimum in ((1, 0), (-1, 1)):
        model = SplitRows([(1, 2, 3), (leaf,), (-2,), (-3,)])
        assert min(loss(w, model.effective) for w in product(range(2), repeat=6)) == optimum
        for w in product(range(2), repeat=6):
            for fill in (0, 1):
                full = w+(fill,)*(model.sites-6)
                assert model.projected(w) == model.physical_choices(full)
        count, maximum = exact_hitting(model, optimum+1)
        print(f"Tree optimum {optimum}, {count} hitting equations, maximum {float(maximum):.6f}")


if __name__ == "__main__":
    main()
