"""An exact Hitting Set cost on prime generators, with a cheap witness."""
from itertools import combinations
from random import Random

from check_horn_deletions_that_change_under_identical_mixed_rows import (
    close, masks, minimum, slot,
)
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from horn_deletions_on_the_measured_cubic_span import corner_list
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from origins_of_a_mixed_activation_map import certifies
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, point, recover, values,
)


def build(width, sets, hit=None):
    """Return old size, generators, oriented zero, deletion, and exchanges."""
    m = len(sets)
    assert m >= 2 and all(0 < row < 1 << width for row in sets)
    n = 4*m+width
    rows, exchanges = [], []
    drop = 0 if hit is None else hit << (4*m)
    orientation = 0
    for j, group in enumerate(sets):
        a = 1 << j
        x, y, z = [1 << (m+3*j+i) for i in range(3)]
        orientation |= z
        rows += [(a|y|z, a), (a|y|z, a|y|z)]
        E = [1 << (4*m+i) for i in bits(group)]
        e0 = E[0] if hit is None else next(e for e in E if e & drop)
        for e in E:
            rows += [(x|y|e, x|y), (x|y|e, x|e), (x|z|e, x|e)]
            if hit is None or e == e0:
                rows.append((x|z|e, x|z))
            else:
                # x(z+e) = x(y+e) + x(y+e0) + x(z+e0).
                exchanges.append(((x|z|e, x|z), [
                    (x|z|e, x|e), (x|y|e, x|y), (x|y|e, x|e),
                    (x|y|e0, x|y), (x|y|e0, x|e0),
                    (x|z|e0, x|z), (x|z|e0, x|e0)]))
    if hit is not None:
        assert all((m & ~drop & ~(v ^ orientation)).bit_count() <= 1 for m, v in rows)
    return n, rows, orientation, drop, exchanges


def triggers(rows):
    pairs = {}
    for m, v in rows:
        pairs.setdefault(m, []).append(v)
    ans = fixed = 0
    for m, (a, b) in pairs.items():
        c = m ^ a ^ b
        assert c.bit_count() == 1
        opposite = c & ~a
        assert not (ans ^ opposite) & c & fixed
        ans |= opposite
        fixed |= c
    assert all(ans & m != v for m, v in rows)
    return ans


def optimum(width, sets):
    return min((w for w in range(1 << width) if all(w & s for s in sets)),
               key=int.bit_count)


def small():
    # Enumerate every orientation on a single block, and form its
    # maximal admissible generating subset with each deletion.
    cases = 0
    for size in (1, 2, 3, 4):
        e = (1 << size)-1
        n, H, *_ = build(size, [e, e])
        rowcount = 2+4*size
        H = H[:rowcount]
        positions = [0, 2, 3, 4]+list(range(8, n))
        scope = sum(1 << i for i in positions)
        words = [sum(1 << positions[i] for i in bits(w)) for w in range(1 << len(positions))]
        # Truth vectors suffice on this single independent block.
        vectors = [sum(int((w & m) == v) << j for j, w in enumerate(words)) for m, v in H]
        full = Span(vectors)
        assert len(full.basis) == 3*size+3
        for drop in words:
            ok = False
            for z in words:
                if z & drop:
                    continue
                cases += 1
                K = Span(f for (m, v), f in zip(H, vectors)
                         if (m & ~drop & ~(v ^ z)).bit_count() <= 1)
                ok |= len(K.basis) == len(full.basis)
            if not drop:
                assert not ok
            if drop & (e << 8):
                assert ok
            assert drop & ~scope == 0
        Z = [w for w in words if all(w & m != v for m, v in H)]
        for m, v in H:
            assert len({w & m for w in Z}) == 6
            assert all(any(not ((w ^ v) & (m ^ (1 << i))) for w in Z) for i in bits(m))
    print("single-block choices", cases)


def multiple():
    rng = Random(547632)
    cases = 0
    for width in range(2, 7):
        for _ in range(10):
            sets = [rng.randrange(1, 1 << width) for _ in range(rng.randrange(2, 6))]
            best = optimum(width, sets)
            n, H, *_ = build(width, sets)
            _, F, _, drop, _ = build(width, sets, best)
            assert len(F) == sum(3*m.bit_count()+3 for m in sets)
            assert close(n, F) == (set(H), len(F))
            assert minimum(n, F)[0] == best.bit_count()
            offset = rng.getrandbits(n)
            triggers([(m, v ^ (offset & m)) for m, v in H])
            cases += 1
    print("overlapping families", cases)
    for t in (2, 3, 5, 8):
        sets = [1 | (2 << j) for j in range(t)]
        n, H, *_ = build(t+1, sets)
        _, F, *_ = build(t+1, sets, 1)
        assert minimum(n, H)[0] == t and minimum(n, F)[0] == 1
        print("shared site", t, "n", n, "costs", 1, t)


def physical():
    # The two first-plane variables are different private lock triggers.
    sets = [3, 3]
    n, H, *_ = build(2, sets)
    N, rows, names = hidden(n, masks(n, H), 62831)
    assert certifies(N, rows, names, masks(n, H))
    for hit in (1, 2):
        _, F, _, _, exchanges = build(2, sets, hit)
        changed = names[:]
        shift = N-8*len(list(combinations(range(n), 3)))
        for remove, source in exchanges:
            for row in source:
                changed[shift+slot(n, *remove)] ^= names[shift+slot(n, *row)]
        assert certifies(N, rows, changed, masks(n, F))
    print("three complete presentations", n, N, len(rows))
    systems = list(presentations(recover(N, rows)))
    assert len(systems) == 2
    for system in systems:
        H = corner_list(system)
        assert minimum(n, H)[0] == 2
        public = system.lift(triggers(H))
        assert not values(rows, point(N, public))
        old = values(names[3:3+n], 2*public+1)
        print("public", len(H), old)


if __name__ == "__main__":
    small()
    multiple()
    physical()
