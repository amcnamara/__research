"""One connected hidden core, degree two and no short relations lost.

The long example connects all steps of the mixed test. A short shared
unit would mark the entire core under the coarse algorithm.
"""

from itertools import combinations
from random import Random

from splitting_a_mixed_clause_at_the_actual_address import (
    chain, clear, components, enumeration, frame, holds, insert, local_supports,
    signed, solve, span, unsigned, vec,
)


def connected(m, seed):
    n, f, truth = chain(m, seed)

    def lit(i):
        return i if truth & unsigned(i) else -i

    # Duplicate the left unit at the first input across the cut.
    assert {lit(7), -lit(2), -lit(3)} in [set(c) for c in f]
    f.append((lit(7), -lit(5), -lit(6)))
    rng = Random(736+seed)
    for v in range(8, n-1, 3):
        # v is an output, v+2 the next input. At the unique answer
        # these two literals miss and the new private bit is forced.
        n += 1
        g = n*rng.choice([1, -1])
        if g > 0:
            truth |= unsigned(n)
        f.append((-lit(v), -lit(v+2), g))
    rng.shuffle(f)
    assert n == 12*m+5 and holds(f, truth)
    core = [r for r in f if min(map(abs, r)) > 6]
    assert len(core) == 6*m-1
    assert len(set(components(range(7, n+1), core).values())) == 1
    assert max(sum(i in c or -i in c for c in core) for i in range(7, n+1)) == 2
    return n, f, truth


def test(m, seed):
    n, f, truth = connected(m, seed)
    ans, st = solve(n, f, 9, fine=True)
    old, coarse = solve(n, f, 9)
    assert old is None and coarse["over"] and coarse["pins"] == n-6
    assert st["pins"] == 3 and not st["tracks"] and st["width"] == 4
    assert st["trim"] and not st["over"] and truth == ans
    print("one core", m, seed, n, len(f), coarse["pins"], st, flush=True)
    return n, f, ans


def proof_sets():
    # Every nonempty combination on a loose path has weight r+2c,
    # c the number of runs. Check the union estimate independently.
    rng = Random(11631)
    n = 29
    core = [(i, i+1, 15+i) for i in range(1, 15)]
    rows = list(map(vec, core))
    for r, x in enumerate(span(rows)):
        runs = (r & ~(r << 1)).bit_count()
        assert x.bit_count() == r.bit_count()+2*runs
    peak = 0
    tries = 0
    hidden = set(range(1, n+1))
    small = [vec(pair) for j in range(3) for pair in combinations(sorted(hidden), j)]
    piv = {}
    for j, x in enumerate(rows):
        assert insert(piv, x, 1 << j) is None
    mod = frame(rows)
    for _ in range(300):
        base = rng.sample(small[1:], 4)
        reference = {}
        for x in base:
            insert(reference, clear(mod, x)[0], x)
        hit = set()
        chosen = []
        for x in small:
            r, lift = clear(reference, clear(mod, x)[0])
            if r:
                continue
            zero, proof = clear(piv, x ^ lift)
            assert zero == 0
            chosen.append(proof)
            hit.update(i for i in hidden if x & unsigned(i))
        assert hit == local_supports(mod, [v for v, _ in reference.values()], hidden)
        for _ in range(10):
            subset = rng.sample(chosen, rng.randrange(1, 1+len(chosen)))
            union = 0
            for t in subset:
                union |= t
            words = span([v for v, _ in frame(subset).values()])
            assert 2 * sum(v.bit_count() for v in words) == union.bit_count()*len(words)
            assert union.bit_count() <= 4*(len(reference)+len(subset))
            tries += 1
        peak = max(peak, len(hit))
    print("path subsets", 1 << len(rows), "tests", tries, "peak names", peak, flush=True)


def run():
    proof_sets()
    enumeration(fine=True)
    test(4, 546)
    test(32, 211)
    for seed in (44, 701):
        n, f, word = test(10, seed)
        signed(n, f, word, seed+159)


if __name__ == "__main__":
    run()
