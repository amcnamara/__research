"""The first spare names and their order on the public hash body."""
from itertools import product, permutations

from extracting_a_witness_from_one_coherent_mask_record_per_fresh_hash import (
    HashBody, rows, parity, public_rows, verify
)
from forced_public_choices_in_two_activation_halves import ternary, clean


def old(row, n):
    need = 3 - len(row)
    pad = [i for i in range(1, n + 1) if i not in map(abs, row)][:need]
    assert len(pad) == need
    for signs in product((1, -1), repeat=need):
        yield clean(tuple(row) + tuple(t * b for t, b in zip(pad, signs, strict=True)))


def compare():
    count = 0
    for n in range(3, 14):
        for size in range(4):
            for names in permutations(range(1, n+1), size):
                for signs in product((1, -1), repeat=size):
                    row = tuple(x*s for x, s in zip(names, signs, strict=True))
                    assert list(ternary(row, n)) == list(old(row, n))
                    count += 1
    print("ordered signed rows", count)


def lifted(n):
    p = HashBody(n, rows(n))
    assert [x for x in range(1 << n) if p.verified(x)] == [1, 2, 4]
    tag = p.field.tag(4, p.t)
    assert p.field.unpack(tag, p.t) == [4]
    # Width one, all three words retained. Sample the last block at
    # both extremes. Verify that both sides use the identical clause list.
    for z in (0, 1):
        h = (1 << p.D)-1 if z else 1
        history = p.history(1, 4, (0,)*(p.q-1), h, z)
        cases = public_rows(p, None, history)
        assert cases[0][p.mark:] == cases[1][p.mark:]
        for b in range(2):
            act = p.complete(history, b, [4])
            assert verify(p, history, b, cases[b], act) == (b == (z ^ parity(h & tag)))
    print("names, tag bits, body sites, slots", n, p.D, p.n, len(p.base))


if __name__ == "__main__":
    compare()
    for size in (3, 4, 5, 8, 9):
        lifted(size)
