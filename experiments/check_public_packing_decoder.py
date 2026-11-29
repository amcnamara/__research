"""Exhaustive switches on a small packet and literal tests on the 361-row source."""

from itertools import product
from random import Random

from decoding_a_public_packing_of_switched_clause_errors import decode_packing, separated_packing
from near_parity_signs_for_blind_row_bases import cyclic_latin_scopes, latin_near_parity_fixture


def verify(scopes, forbidden, marked, packing, switch):
    rows = tuple(f ^ sum(((switch >> (v-1)) & 1) << j for j, v in enumerate(row))
                 for row, f in zip(scopes, forbidden))
    seen = set()

    def query(i):
        assert i not in seen
        seen.add(i)
        return rows[i]

    word, reported, support = decode_packing(scopes, query, packing)
    assert len(seen) == max(v for row in scopes for v in row)-2+len(packing)
    actual = sum(all(((word >> (v-1)) & 1) == ((f >> j) & 1) for j,v in enumerate(row))
                 for row, f in zip(scopes, rows))
    assert reported == actual == 0 and support == marked
    return len(seen)


def run():
    rng = Random(1297)
    scopes = cyclic_latin_scopes(3)
    packing = separated_packing(scopes)
    assert packing == (0,)
    count = reads = 0
    for marked, switch in product((frozenset(), frozenset(packing)), range(512)):
        forbidden = tuple(rng.choice((3,5,6) if i in marked else (1,2,4,7))
                          for i in range(len(scopes)))
        reads += verify(scopes, forbidden, marked, packing, switch)
        count += 1
    rows, _ = latin_near_parity_fixture()
    scopes = tuple(tuple(abs(v) for v in row) for row in rows)
    corners = tuple(sum((v < 0) << j for j,v in enumerate(row)) for row in rows)
    marked = frozenset(i for i,f in enumerate(corners) if f.bit_count() % 2 == 0)
    assert marked == {57}
    for _ in range(16):
        reads += verify(scopes, corners, marked, (57,), rng.getrandbits(57))
        count += 1
    return count, reads


if __name__ == "__main__":
    print("Perfect words with recovered support, distinct signed-row reads", run())
