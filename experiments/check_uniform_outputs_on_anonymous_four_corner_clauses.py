"""Exhaust all fair seeds and compare with literal perfect words after signed renaming."""

from collections import Counter
from itertools import combinations, product
from random import Random

from counting_logic_through_reference_hubs import (
    expand_base, four_corners, old_xor_word, uniform_old_xor_word,
)


def forbidden_bits(_):
    raise AssertionError("this input requires no fair bits")


def literal_law(clauses):
    names = sorted({abs(x) for c in clauses for x in c})
    ids = {v:i for i,v in enumerate(names)}
    banks = Counter((sum(1 << ids[abs(x)] for x in c),
                     sum(1 << ids[-x] for x in c if x < 0)) for c in clauses)
    perfect = {w for w in range(1 << len(names))
               if all(w & scope != corner for scope, corner in banks)}
    return ids, banks, perfect


def packed(word, ids):
    assert set(word) == set(ids)
    return sum(word[v] << i for v,i in ids.items())


def indexed_draws(clauses, ids, perfect):
    one = old_xor_word(clauses)
    if not perfect:
        assert one is None and uniform_old_xor_word(clauses, forbidden_bits) is None
        return 0
    assert packed(one, ids) in perfect
    d = len(perfect).bit_length() - 1
    assert len(perfect) == 1 << d
    seen = set()
    for seed in range(1 << d):
        requests = []

        def randbits(width):
            requests.append(width)
            return seed

        word = uniform_old_xor_word(iter(clauses), randbits)
        assert requests == ([d] if d else [])
        seen.add(packed(word, ids))
    assert seen == perfect
    return len(seen)


def renamed(clauses, rng):
    names = sorted({abs(x) for c in clauses for x in c})
    new = dict(zip(names, rng.sample(range(101, 1001), len(names))))
    flip = {v:rng.randrange(2) for v in names}
    rows = [rng.sample([new[abs(x)]*(-1 if (x < 0) ^ flip[abs(x)] else 1)
                        for x in c], 3) for c in clauses]
    rng.shuffle(rows)
    return rows, new, flip


def twin_orbit(base, ids, banks, perfect):
    sites = sorted({v for scope,_ in base for v in scope})
    orbit = set()
    for bit_values in product((0, 1), repeat=len(sites)):
        shift = dict(zip(sites, bit_values))
        if any(sum(shift[v] for v in scope) % 2 for scope,_ in base):
            continue
        # Swapping the original two names preserves signs of literals.
        perm = {i:ids[1 + ((v-1) ^ shift[(v+1)//2])] for v,i in ids.items()}

        def move(w):
            return sum(((w >> i) & 1) << j for i,j in perm.items())

        assert Counter({(move(s), move(c)):n for (s,c),n in banks.items()}) == banks
        orbit.add(move(min(perfect)))
    assert orbit == perfect
    return len(orbit)


def anonymous_instances():
    rng = Random(84283)
    scopes = tuple(combinations(range(1, 5), 3))
    banks_by_scope = ((), (0,), (1,), (0, 0), (0, 0, 1))
    inputs = assignments = seeds = translations = conflicts = 0
    for state in product(banks_by_scope, repeat=len(scopes)):
        base = [(s,b) for s,charges in zip(scopes, state) for b in charges]
        rows = expand_base(base, align_addresses=bool(inputs % 2))
        ids, banks, perfect = literal_law(rows)
        seeds += indexed_draws(rows, ids, perfect)
        if perfect:
            translations += twin_orbit(base, ids, banks, perfect)
        if (0, 0, 1) in state:
            assert not perfect
            conflicts += 1

        received, new, flip = renamed(rows, rng)
        rid, _, rperfect = literal_law(received)
        transported = {sum((((w >> i) & 1) ^ flip[v]) << rid[new[v]]
                           for v,i in ids.items()) for w in perfect}
        assert rperfect == transported
        seeds += indexed_draws(received, rid, rperfect)
        assignments += 2 << len(ids)
        inputs += 1
    return inputs, assignments, seeds, translations, conflicts


def exceptional_inputs():
    full = four_corners((11, 28, 32), 1)
    malformed = (full[:3], full + full[:1], [(1, 1, 2)], [(1, 2)])
    for clauses in malformed:
        for choose in (old_xor_word, lambda rows: uniform_old_xor_word(rows, forbidden_bits)):
            try:
                choose(clauses)
            except ValueError:
                pass
            else:
                raise AssertionError("malformed four-corner input was accepted")
    # The four distinct base scopes sum to zero. No single scope has both charges.
    base = [((1, 2, 3), 1), ((1, 4, 5), 0), ((2, 4, 6), 0), ((3, 5, 6), 0)]
    rows, _, _ = renamed(expand_base(base), Random(11))
    ids, _, perfect = literal_law(rows)
    assert not perfect and indexed_draws(rows, ids, perfect) == 0
    assert uniform_old_xor_word((), forbidden_bits) == {}
    assert len(literal_law(full)[2]) == 4
    ids, _, perfect = literal_law(full)
    assert indexed_draws(full, ids, perfect) == 4
    return len(malformed), 1 << len({abs(x) for c in rows for x in c})


if __name__ == "__main__":
    print("companions, literal words tested, indexed outputs, copy translations, conflicts",
          anonymous_instances())
    print("malformed families and words in a globally inconsistent print", exceptional_inputs())
