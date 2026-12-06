"""Replay arbitrary regular assignments and verify each supplied row of the loss certificate."""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from random import Random

import z3

from check_sat_loss_at_five_row_junctions import literal_masks, print_native
from check_the_positive_loss_gap_on_five_use_rainbow_sat import YES
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image, regular_word
from five_use_sat_with_the_received_majority_rainbow_gauge import fixed_block
from reading_a_matching_selection_from_an_arbitrary_signed_sat_word import MatchingWordReader, PAIRS, bank_vote
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def arbitrary_private_check():
    for arity in (1, 2, 3):
        block = fixed_block(arity)
        names = [None, *(z3.Bool(f"s{i}") for i in range(1, len(block.phases)+1))]
        solver = z3.Solver()
        solver.add(*(z3.Or(*(names[x] if x > 0 else z3.Not(names[-x]) for x in row)) for row in block.rows))
        pairs = []
        for position in range(arity):
            votes = []
            for side in range(2):
                start = 1+3**arity+12*position+6*side
                # Build the truth table independently from mandatory positive/negative coordinates.
                accepted = [bits for bits in product((0, 1), repeat=6)
                            if any(all(bits[j] == (pair[1] == phase) for j, pair in enumerate(PAIRS)
                                       if pair[1] != (phase+2) % 3) for phase in range(3))]
                assert len(accepted) == 12
                assert all(bank_vote(bits) == (bits in accepted) for bits in product((0, 1), repeat=6))
                votes.append(z3.Or(*(z3.And(*(names[start+j] == bool(b) for j, b in enumerate(bits)))
                                     for bits in accepted)))
            pairs.append(votes)
        solver.add(z3.Or(*(a != b for a, b in pairs), z3.Sum(*(z3.If(a, 1, 0) for a, b in pairs)) != 1))
        assert solver.check() == z3.unsat
        print("arbitrary-private counterexample excluded", arity, len(block.rows), len(block.phases), flush=True)


def native_word(rows, bits, charges, decorated):
    """Use the proved original regular-row projection and the actual native one-row template."""
    private = 13 if decorated else 10
    count = 25 if decorated else 19
    root = int(decorated)

    @cache
    def template(signs, raw):
        row = tuple((j+1)*sign for j, sign in enumerate(signs))
        _, _, blocks = print_native([row], decorated)
        return lift_word([row], raw, decorated, root, False), literal_masks(blocks[0])

    word = bytearray(max(bits)+2)
    for name, bit in bits.items():
        word[name] = bit
    word[-1] = root
    requested = {i for indices in charges.values() for i in indices}
    failed_names = {}
    total = 0
    for i, row in enumerate(rows, 1):
        signs = tuple(1 if lit > 0 else -1 for lit in row)
        raw = sum(bits[abs(lit)] << j for j, lit in enumerate(row))
        packed, masks = template(signs, raw)
        if i in requested or i % 997 == 0:
            packed ^= 1 << (4 + i % private)  # Corrupt a genuine chosen private site.
        word.extend((packed >> j) & 1 for j in range(4, 4+private))
        for k, (positive, negative) in enumerate(masks, 1):
            if not (packed & positive) and packed & negative == negative:
                total += 1
                if i in requested:
                    failed_names.setdefault(i, (i-1)*count+k)
    assert requested == failed_names.keys() and len(set(failed_names.values())) == len(requested)
    assert len(word) == max(bits)+2+private*len(rows) and len(rows)*count == (12262500 if decorated else 9319500)
    return total, len(failed_names), sha256(word[1:]).hexdigest()


def verify_result(reader, word, result):
    chart = reader.chart
    bad = {e for e, scope in chart.scopes.items() if sum(result.selected[v] for v in scope) != 1}
    assert bad == result.charges.keys()
    named = {i for indices in result.charges.values() for i in indices}
    assert len(named) == 15*len(bad)
    for i in named:
        assert all(word[abs(lit)] != (lit > 0) for lit in reader.rows[i-1])
    assert result.incoming_loss == sum(all(word[abs(lit)] != (lit > 0) for lit in row) for row in reader.rows)
    return Counter((len(chart.scopes[e]), sum(result.selected[v] for v in chart.scopes[e])) for e in bad)


def run():
    arbitrary_private_check()
    shores = (tuple(range(6)),)*3
    triples = (*YES, *((z+3, x+3, y+3) for x, y, z in YES))
    image = matching_image(shores, triples)
    regular, copies = regularize_five(image.rows())
    assert len(regular) == 490500
    # Producer-side controls. The second component uses an independent cyclic shore rotation.
    good = (0, 1, 0, 0, 1, 1)
    under = (0, 0, 1, 1, 0, 0)
    over = (0, 1, 0, 1, 1, 1)
    prepared = {b: regular_word(image, copies, b+b)[0] for b in (good, under, over)}
    component = {}
    for scope, names in zip(image.source, image.names, strict=True):
        for v in names:
            assert component.setdefault(v, scope[0]//6) == scope[0]//6
    rng = Random(667351)
    names = list(range(1, len(copies)+1))
    rng.shuffle(names)
    flip = [0, *(rng.getrandbits(1) for _ in names)]
    def rename(lit):
        return names[abs(lit)-1] * (-1 if (lit < 0) ^ flip[abs(lit)] else 1)
    rows = []
    for row in regular:
        rotated = list(map(rename, row))
        rng.shuffle(rotated)
        rows.append(tuple(rotated))
    rng.shuffle(rows)
    reader = MatchingWordReader(rows)
    assert len(reader.groups) == 2 and len(reader.chart.scopes) == 18
    for label in ("tight", "mixed", "misaligned", "moving", "private-noise", "fair"):
        word = {}
        for (v, level, index), physical in copies.items():
            copy = 5*level + index
            part = component[v]
            chosen = under
            if label == "misaligned":
                chosen = good if copy == 14*part else under
            elif label == "moving":
                chosen = under if (copy+part) % 2 else over
            elif label == "mixed" and part:
                chosen = over
            bit = prepared[chosen][physical]
            if label == "fair":
                bit = rng.getrandbits(1)
            if label == "private-noise" and (physical*61 % 997) < 5:
                bit ^= 1
            word[names[physical-1]] = bit ^ flip[physical]
        result = reader.decode(word)
        faults = verify_result(reader, word, result)
        if label == "tight":
            assert faults == {(1, 0): 6} and result.incoming_loss == result.failed_blocks == 90
        if label == "mixed":
            assert faults == {(1, 0): 3, (2, 2): 2, (3, 2): 1} and result.incoming_loss == 135
            for decorated in (False, True):
                print("physical corruption, price, named distinct failures, full-word digest",
                      decorated, *native_word(rows, word, result.charges, decorated), flush=True)
        if label == "misaligned":
            assert not faults and result.failed_work_rows == 84
            assert all(sorted(len(bad) for _, bad in group) == [0]+[3]*14 for group in result.copy_faults)
        if label == "moving":
            assert len(result.charges) == 6
            assert all(not set.intersection(*(set(bad) for _, bad in group)) for group in result.copy_faults)
            assert any(reader.row_owner[i-1][1] != e for e, indices in result.charges.items() for i in indices)
        print(label, "wrong elements, blocks hit, work loss, total loss, arity/count",
              len(faults) and sum(faults.values()), result.failed_blocks, result.failed_work_rows,
              result.incoming_loss, dict(faults), flush=True)


if __name__ == "__main__":
    run()
