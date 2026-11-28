"""Exact source, gate, reward, and clipping checks for pins on a negative SAT source."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt, prod


def source(core, path):
    rows = [(lit,) for x in range(1, core+1) for lit in (x, -x)]
    rows += [(-x, x % core + 1) for x in range(1, core+1)]
    previous = 1
    for new in range(core+1, core+path+1):
        rows.append((previous, -new))
        previous = new
    return rows


def truth(word, literal):
    return ((word >> (abs(literal)-1)) & 1) ^ (literal < 0)


def validate_sources():
    fixtures = words = 0
    for core in range(3, 8):
        for path in range(5):
            rows = source(core, path)
            p = core+path
            assert len(rows) == 3*core+path
            incidence = Counter(x for row in rows for x in {abs(lit) for lit in row})
            assert set(incidence) == set(range(1, p+1)) and max(incidence.values()) <= 5
            reached = {1}
            for _ in range(p):
                for row in rows:
                    scope = {abs(lit) for lit in row}
                    if scope & reached:
                        reached |= scope
            assert len(reached) == p
            losses = []
            for word in range(1 << p):
                bits = [(word >> i) & 1 for i in range(p)]
                old = bits[:core]
                chain = [old[0], *bits[core:]]
                loss = sum(not any(truth(word, lit) for lit in row) for row in rows)
                assert loss == core + sum(a>b for a, b in zip(old, old[1:]+old[:1])) + sum(
                    a<b for a, b in zip(chain, chain[1:]))
                if word == (1 << core)-1:
                    assert loss == core
                losses.append(loss)
            assert min(losses) == core
            words += len(losses)
            fixtures += 1
    return fixtures, words


def gate_enumeration(literals, sector):
    # Each of the four forbidden triples produces one printed guard clause.
    first, left, right = literals
    forbidden = [(t, value, 1-(t & value)) for t, value in product(range(2), repeat=2)]
    return tuple(sum((sector, 1-first, gate) == row for row in forbidden) +
                 int(gate and not (left or right)) for gate in range(2))


def closed_gate(literals, sector, lam):
    first, left, right = literals
    if left or right:
        return 1+lam
    return 2*lam if sector and not first else 1+lam*lam


def mass_checks():
    """Enumerate gate words and reward words separately at fixed homogeneous selectors."""
    gates_checked = rewards_checked = fibers = clipped = 0
    for core, path in ((3, 0), (3, 1), (3, 2)):
        short = source(core, path)
        p, m = core+path, len(short)
        selectors = (isqrt(p+m-1)+1)**2
        # Pad in two literal orders, including one with each original binary head at the tail.
        for reverse in (False, True):
            rows = []
            for raw in short:
                row = raw[::-1] if reverse else raw
                rows.append(row + (row[-1],)*(3-len(row)))
            pins = [(), ((1, 1),), ((1, 0), (2, 1)),
                    tuple((v, 1) for v in range(1, core+1))]
            lam = F(1, 32)
            masses = [[], []]
            losses = []
            for sector in range(2):
                reward_hist = Counter(0 if sector else word.bit_count()
                                      for word in range(1 << selectors))
                rewards_checked += 1 << selectors
                reward = sum(count*lam**k for k, count in reward_hist.items())
                assert reward == (2**selectors if sector else (1+lam)**selectors)
                for word in range(1 << p):
                    literals = [tuple(truth(word, a) for a in row) for row in rows]
                    failures = sum(not any(row) for row in literals)
                    if not sector:
                        losses.append(failures)
                    alternatives = [gate_enumeration(row, sector) for row in literals]
                    # Gates share raw inputs, which are fixed in this enumeration.
                    exponents = [0]
                    for left, right in alternatives:
                        exponents = [v+change for v in exponents for change in (left, right)]
                    gates_checked += len(exponents)
                    gate = sum(count*lam**k for k, count in Counter(exponents).items())
                    assert gate == prod(closed_gate(row, sector, lam) for row in literals)
                    active_pins = 0 if sector else word.bit_count()
                    masses[sector].append(reward*gate*lam**active_pins)
            for pin in pins:
                compatible = [w for w in range(1 << p) if all(truth(w, v) == b for v,b in pin)]
                passive, active = (sum(table[w] for w in compatible) for table in masses)
                r, j = len(pin), sum(b for _,b in pin)
                f = min(losses[w] for w in compatible)
                assert lam**j <= passive <= lam**j*(1+lam)**(p-r+selectors+m)
                assert 2**selectors*lam**f <= active <= 2**(p-r+selectors+m)*lam**f
                if f <= j:
                    odds_cap = ((1+lam)**2 / 2)**selectors * lam**(j-f)
                    assert passive/active <= odds_cap
                    w = active/(active+passive)
                    cutoff = F(1, 2**(p-r+m+2*selectors))
                    z = min(w, cutoff)
                    moment = w*w/z + (1-w)**2/(1-z)
                    assert moment >= (1-odds_cap)**2/cutoff and w > cutoff
                    clipped += 1
                fibers += 1
    return gates_checked, rewards_checked, fibers, clipped


def original_constants():
    # N=(ceil sqrt(p+m))² <= (2 sqrt(m)+1)² <= 81m/16 for m >= 16.
    assert 4 + F(4, 4) + F(1, 16) == F(81, 16)
    assert F(102, 100)**16 < 2
    assert 2*4 + (3+F(1, 16))*F(81, 16) < 96*(1-F(3, 4))
    lam = F(1, 2**96)
    assert F(101, 100)*(1+2*lam)*(1+lam)**2/2 < F(52, 100)
    assert F(101, 100)*(1+2*lam) < F(102, 100)
    counts = 0
    for m in range(16, 1001):
        for p in (1, m, 2*m, 3*m-1, 3*m):
            selectors = (isqrt(p+m-1)+1)**2
            assert p+m <= selectors <= F(81, 16)*m
            assert 2*(p+m) + (3+F(1, 16))*selectors <= 24*m
            counts += 1
        for gamma in (F(1, 16), F(1, 8), F(1, 4), F(1, 3)):
            core = ceil(gamma*m)
            if core < 3 or 3*core > m:
                continue
            path = m-3*core
            assert 0 <= core-gamma*m < 1 and 3*core+path == m
            if gamma < F(1, 3):
                assert path > (1-3*gamma)*m-3
            else:
                assert path == 0
    return counts


def gap_backbone(old, dummy, anchors):
    p = max(abs(lit) for row in old for lit in row)
    h = list(range(p+1, p+len(old)+1))
    z = list(range(h[-1]+1, h[-1]+dummy+1))
    rows = list(old)
    rows.extend((-i, j) for i, j in zip(h, h[1:]+h[:1]))
    rows.extend((-i, a) for i, a in zip(h, anchors))
    rows.extend((lit,) for i in z for lit in (i, -i))
    rows.extend((-i, j) for i, j in zip(z, z[1:]))
    rows.append((-h[0], z[0]))
    return rows, p, h, z


def backbone_checks():
    sources = (
        [(1,), (2,), (-3,)],                         # disconnected SAT
        [(1,), (-1,), (2,)],                         # NO by at least one row
        [(1,-2,3), (-1,2,-3), (3,), (-2,)],
        [(1,), (-1,), (2,), (-2,), (3,), (-3,)],     # NO, two dummy ports
        [(1,2), (1,-3), (2,3), (-1,-2), (-2,3), (1,3)],
    )
    lam = F(1, 32)
    fixtures = words = fibers = negative = 0
    for old in sources:
        M = len(old)
        dummy = 2 if M == 6 else 1
        gamma = F(dummy, 3*(M+dummy))
        old_gap = F(1, 4)
        assert gamma <= min(old_gap, F(1,12)) and 3*gamma*M/(1-3*gamma) == dummy
        for side in (0, -1):
            rows, original_sites, h, z = gap_backbone(old, dummy, [c[side] for c in old])
            p, m = z[-1], len(rows)
            assert m == 3*(M+dummy) and gamma*m == dummy
            assert p+m-dummy <= 8*M
            def degrees(items):
                return Counter(v for c in items for v in {abs(l) for l in c})
            assert max(degrees(rows).values()) <= max(4, 2*max(degrees(old).values()))
            seen = {h[0]}
            for _ in range(p):
                for c in rows:
                    scope = {abs(l) for l in c}
                    if seen & scope:
                        seen.update(scope)
            assert len(seen) == p

            losses = [sum(not any(truth(x, lit) for lit in c) for c in old)
                      for x in range(1 << original_sites)]
            best = min(losses)
            assert best == 0 or best >= old_gap*M
            pinned_mins = [m+1]*len(losses)
            completion_mins = pinned_mins.copy()
            bad_active_gate_mass = F(0)
            total_active_gate_mass = F(0)
            for word in range(1 << p):
                x = word & ((1 << original_sites)-1)
                full_loss = sum(not any(truth(word, lit) for lit in c) for c in rows)
                assert full_loss >= dummy+losses[x]
                completion_mins[x] = min(completion_mins[x], full_loss)
                if all(truth(word, v) for v in z):
                    pinned_mins[x] = min(pinned_mins[x], full_loss)
                    if not any(truth(word, v) for v in h):
                        assert full_loss == dummy+losses[x]
                    gates = prod(closed_gate(tuple(truth(word, a) for a in (c+(c[-1],)*(3-len(c)))),
                                             1, lam) for c in rows)
                    total_active_gate_mass += gates
                    if losses[x] >= old_gap*M/2:
                        bad_active_gate_mass += gates
            assert pinned_mins == completion_mins == [dummy+loss for loss in losses]
            assert total_active_gate_mass >= lam**(dummy+best)
            assert bad_active_gate_mass <= 2**(p-dummy+m)*lam**(dummy+ceil(old_gap*M/2))
            if best:
                assert bad_active_gate_mass == total_active_gate_mass
                negative += 1
            else:
                assert bad_active_gate_mass < total_active_gate_mass
            fixtures += 1
            words += 1 << p
            fibers += len(losses)

    # For M>=16, p+m <= 25M/3 < 9M and the ceiling-square costs at most this.
    assert F(25, 3) < 9 and (3+F(1,4))**2 < 11
    assert F(11,16)+8-48 < -39
    for M in range(16, 301):
        for dummy in (1, M//3):
            gamma = F(dummy, 3*(M+dummy))
            assert 3*gamma*M/(1-3*gamma) == dummy and gamma <= F(1, 12)
            p, m = 4*M+dummy, 3*(M+dummy)  # maximum p for an old M-row source
            selectors = (isqrt(p+m-1)+1)**2
            assert p+m-dummy <= 8*M and selectors < 11*M
            assert F(96, 1)/gamma * (gamma*M/2) == 48*M
    return fixtures, words, fibers, negative


if __name__ == "__main__":
    fixtures, words = validate_sources()
    gates, rewards, fibers, clipped = mass_checks()
    grid = original_constants()
    print(f"{fixtures} connected sources and {words:,} raw words with their exact failure counts.")
    print(f"{gates:,} gate words, {rewards:,} reward words, {fibers} pinned sector ratios "
          f"and {clipped} clipped-moment bounds.")
    print(f"{grid:,} rounded selector squares and the original-strength three-quarter margin.")
    fixtures, words, fibers, negative = backbone_checks()
    print(f"{fixtures} backbone lifts ({negative} old NO cases), {words:,} full words "
          f"and {fibers} pinned old-word minima, including the active nonpassing bound.")
