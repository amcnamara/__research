"""Price overlap-consistent guard packets against every word of a signed NO cell."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, islice, product

from check_affine_xor_path_evidence import direct_loss, encode, evidence_rows, satisfies
from check_two_layers_of_path_observations import equal, layers_for_rows, lift
from reading_one_affine_path_syndrome import switch_clauses


def signed_cell():
    scopes = islice(combinations(range(1, 18), 3), 640)
    clauses = []
    for i, scope in enumerate(scopes):
        mask = sha256(f"guard-packet:{i}".encode("ascii")).digest()[0]
        clauses.append(tuple(-v if mask >> j & 1 else v for j, v in enumerate(scope)))
    return clauses


def satisfied_masks(clauses, variables):
    """Each bit names a row satisfied by at least one literal in this half-word."""
    masks = [0]
    for var in variables:
        pos = sum(1 << i for i, row in enumerate(clauses) if var in row)
        neg = sum(1 << i for i, row in enumerate(clauses) if -var in row)
        masks = [mask | neg for mask in masks] + [mask | pos for mask in masks]
    return masks


def loss_histogram(clauses):
    left = satisfied_masks(clauses, range(1, 9))
    right = satisfied_masks(clauses, range(9, 18))
    return Counter(len(clauses) - (a | b).bit_count() for a in left for b in right)


def packet_controls():
    tested = 0
    for signs in product((-1, 1), repeat=3):
        clause = tuple(var * sign for var, sign in enumerate(signs, 1))
        guarded = switch_clauses([clause], 0)
        triples, checks, matching = layers_for_rows(14, evidence_rows(guarded))
        for switch in (0, 1):
            words = []
            for truth in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)):
                bits = tuple(t ^ (s < 0) for t, s in zip(truth, signs))
                assignment = dict(enumerate(bits, 1))
                assignment.update({4: switch, 5: 1 - truth[0] if switch else 0})
                cloned = lift(encode(guarded, assignment))
                assert direct_loss(guarded, assignment) == 0 and cloned.bit_count() == 36
                assert equal(cloned, triples) and satisfies(checks, cloned) and equal(cloned, matching)
                words.append(bits)
                tested += 1
            for i, j in combinations(range(3), 2):
                assert len({(w[i], w[j]) for w in words}) == 4
    for switch, weight in ((0, 42), (1, 18)):
        assert lift(encode([(4, 4, 4)], {4: switch})).bit_count() == weight
    return tested


if __name__ == "__main__":
    cell = signed_cell()
    scopes = [tuple(map(abs, row)) for row in cell]
    assert len(set(scopes)) == len(cell) == 640
    assert all((1, 2, v) in scopes for v in range(3, 18))
    no, yes = loss_histogram(cell), loss_histogram(scopes)
    assert sum(no.values()) == sum(yes.values()) == 2**17
    assert (min(no), no[min(no)], min(yes)) == (47, 2, 0)
    left = satisfied_masks(cell, range(1, 9))
    right = satisfied_masks(cell, range(9, 18))
    for word in range(0, 2**17, 4093):
        assignment = {v: (word >> (v - 1)) & 1 for v in range(1, 18)}
        assert 640 - (left[word % 256] | right[word // 256]).bit_count() == direct_loss(cell, assignment)
    r, t = 20, 1300
    base = 18 * t
    print(f"{packet_controls()} literal packet atoms; {sum(no.values())} words per signing")
    print(f"NO minimum {min(no)} ({no[min(no)]} minimizers); YES minimum {min(yes)}")
    print("Relaxed sectors (off,on)", (base + 24 * r, base))
    print("Integral NO sectors", (base + 24 * r, base + 24 * min(no)))
