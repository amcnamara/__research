"""Check the attachment-read bounds against literal rows and adaptive decision trees."""

from functools import cache
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from attachment_reads_on_switched_triangles import (
    FLAT, TURN, complete_actions, complete_records, covering_guesses,
    deterministic_candidates, four_wise_columns, one_word_probability, random_candidate,
    strict_budget,
)
from check_affine_xor_path_evidence import direct_loss
from check_joint_parity_messages_for_clause_windows import parity_attachments
from check_planar_cold_clause_partition import pair_rows
from check_short_trace_contexts import literal_packet


BITS = (0, 1)
EVEN = [bits for bits in product(BITS, repeat=3) if sum(bits) % 2 == 0]


def desired(j, switches):
    return (FLAT, TURN)[(j % 2) ^ ((switches >> (j // 2)) & 1)]


def local_tables():
    law = parity_attachments(2, False)
    count = 0
    for pos, transfer in enumerate(law.transfers):
        packet = transfer.packet
        edge = packet.edge
        sites = [*edge, packet.left, packet.right, *packet.helpers]
        pref = pos % 2 if pos < 4 else 0
        for bits in product(BITS, repeat=len(sites)):
            word = dict(zip(sites, bits))
            charge = 8 * ((bits[0] ^ bits[1]) != pref)
            assert direct_loss(packet.rows[:32], word) == charge
            assert direct_loss(packet.rows, word) >= charge
            if all(bits[2:]):
                assert direct_loss(packet.rows, word) == charge
            count += 1
    return count


def literal_words():
    checked = 0
    for n in (2, 4):
        for switches in range(1 << (n // 2)):
            law = parity_attachments(n, False, switches)
            assert len(law.clauses) == 117 * n
            for records in product(EVEN, repeat=n):
                word = complete_records(records)
                assert set(word) == set(range(1, 11*n + 2))
                wrong = sum(record != desired(j, switches) for j, record in enumerate(records))
                assert direct_loss(law.core_rows, word) == 0
                assert direct_loss(law.clauses, word) == 16 * wrong
                checked += 1
    return checked


def passing_layouts(actions, budget):
    mask = 0
    for switches in range(1 << len(actions)):
        cost = sum(1 if bit is None else 2 * (bit != ((switches >> j) & 1))
                   for j, bit in enumerate(actions))
        if cost <= budget:
            mask |= 1 << switches
    return mask


def adaptive_and_list_checks():
    node_count = action_count = pair_count = 0
    for k in range(1, 6):
        for budget in range(k + 1):
            covers = [passing_layouts(a, budget) for a in product((None, 0, 1), repeat=k)]
            action_count += len(covers)
            if k <= 4:
                max_pair = max((a | b).bit_count() for a, b in product(covers, repeat=2))
                p = one_word_probability(k, budget)
                assert Fraction(max_pair, 1 << k) == min(1, 2*p)
                pair_count += len(covers)**2

            @cache
            def optimum(fixed, values, queries):
                nonlocal node_count
                free = [i for i in range(k) if not (fixed >> i) & 1]
                if queries:
                    counts = []
                    for i in free:
                        new = fixed | (1 << i)
                        counts.append(optimum(new, values, queries - 1)
                                      + optimum(new, values | (1 << i), queries - 1))
                    result = max(counts)
                else:
                    compatible = sum(1 << s for s in range(1 << k) if s & fixed == values)
                    result = max((compatible & cover).bit_count() for cover in covers)
                assert Fraction(result, 1 << len(free)) == one_word_probability(len(free) - queries, budget)
                node_count += 1
                return result

            for queries in range(k + 1):
                optimum(0, 0, queries)
    return node_count, action_count, pair_count


def covering_checks():
    column_count = layout_count = 0
    for size in (1, 2, 5, 11, 32):
        columns = four_wise_columns(size)
        for degree in range(1, min(4, size) + 1):
            for subset in combinations(columns, degree):
                total = 0
                for col in subset:
                    total ^= col
                assert total
                column_count += 1
        assert (1 << max(columns).bit_length()) <= 2*(1 + sum(comb(size, i) for i in range(4)))
    for unread in range(1, 10):
        for deficit in range(1, unread + 1):
            masks = set(covering_guesses(unread, deficit))
            for layout in range(1 << unread):
                assert any(unread - 2*(layout ^ m).bit_count() >= deficit for m in masks)
                layout_count += 1
    return column_count, layout_count


def public_size_words():
    rng = Random(47182)
    checked = 0
    for n in (22, 44):
        k = n // 2
        for layout in (0, (1 << k) - 1, rng.getrandbits(k)):
            law = parity_attachments(n, False, layout)
            for q in (0, k - strict_budget(k), k):
                names = rng.sample(range(k), q)
                known = {j: (layout >> j) & 1 for j in names}
                for word in deterministic_candidates(k, known):
                    loss = direct_loss(law.clauses, word)
                    checked += 1
                    if 16 * loss < len(law.clauses):
                        break
                else:
                    raise AssertionError("the deterministic complete-word list missed a layout")
                candidate = random_candidate(k, known, rng)
                if q >= k - strict_budget(k):
                    assert 16 * direct_loss(law.clauses, candidate) < len(law.clauses)
    return checked


def streaming_loss(n, switches, word):
    """Use the literal constructors without keeping the full large network in memory."""
    rows = loss = 0
    for j in range(n):
        a = 2*j + 1
        for role, (u, v) in enumerate(((a, a+1), (a+1, a+2), (a+2, a))):
            row = (u, v, 2*n + 2 + 3*j + role)
            loss += direct_loss((row, tuple(-i for i in row)), word)
            rows += 2
    first = 5*n + 2
    for role, offset in enumerate((0, 0, 2)):
        for j in range(n):
            i = role*n + j
            pos = (j + offset) % n
            triangle = pos ^ ((switches >> (pos // 2)) & 1)
            a = 2*triangle + 1
            edge = ((a, a+1), (a+1, a+2), (a+2, a))[role]
            pref = j % 2 if role < 2 else 0
            left, right, helper = first + i, first + (i + 1) % (3*n), first + 3*n + i
            link = literal_packet(left, right, helper, "A" if i % 2 == 0 else "B", edge)
            padded = [row for u, v in product(BITS, repeat=2) if u ^ v != pref
                      for row in pair_rows(*edge, (u, v), left)]
            loss += 8 * direct_loss(padded, word) + direct_loss(link.rows, word)
            rows += 8 * len(padded) + len(link.rows)
    return loss, rows


def strict_boundary():
    for switches in range(4):
        law = parity_attachments(4, False, switches)
        for actions in product((None, 0, 1), repeat=2):
            word = complete_actions(actions)
            assert streaming_loss(4, switches, word) == (direct_loss(law.clauses, word), len(law.clauses))
    k = 1408
    switches = Random(7891).getrandbits(k)
    scores = []
    for q in (121, 122):
        word = complete_actions([(switches >> j) & 1 if j < q else None for j in range(k)])
        loss, total = streaming_loss(2*k, switches, word)
        assert 16*loss == total - 256*(q-121)
        scores.append(loss)
    return total, scores


if __name__ == "__main__":
    print("Literal local states and complete words", local_tables(), literal_words(), flush=True)
    print("Adaptive subproblems, one-word actions and two-word lists", adaptive_and_list_checks(), flush=True)
    print("Column independence checks and deterministic covering tests", covering_checks(), flush=True)
    print("Complete words scored on public 22- and 44-triangle layouts", public_size_words(), flush=True)
    print("Strict boundary on the large original printing", strict_boundary(), flush=True)
