"""Decode locally valid three-copy SAT lists that disagree on their common names."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from decoding_erased_three_and_five_label_sat_answers import check_reply, omitted_rows, seven_form_word
from decoding_old_witnesses_from_short_odd_outer_lists import ListPromiseError


def named_reports(clauses, question, labels, arities):
    """Yield a named key and its parity mask for each choice of one site per chosen copy."""
    for size in arities:
        for axes in combinations(range(3), size):
            for offsets in product(range(3), repeat=size):
                names = tuple(abs(clauses[question[a]][i]) for a, i in zip(axes, offsets))
                mask = 0
                for y in labels:
                    bits = sum(((y >> (3*a+i)) & 1) << j for j, (a,i) in enumerate(zip(axes,offsets)))
                    mask ^= 1 << bits
                yield (axes, names), mask


def conflict_covers(buckets):
    """Find two covers of the disagreement graph by processing each incidence once."""
    minorities, matched = set(), set()
    for classes in buckets.values():
        if len(classes) <= 1:
            continue
        mode = max(classes, key=lambda mask: (len(classes[mask]), -mask))
        for mask, record_ids in classes.items():
            if mask != mode:
                minorities.update(record_ids)
        stacks = [[i for i in ids if i not in matched] for ids in classes.values()]
        stacks = [stack for stack in stacks if stack]
        while len(stacks) > 1:
            first, second = stacks.pop(), stacks.pop()
            matched.add(first.pop())
            matched.add(second.pop())
            if first:
                stacks.append(first)
            if second:
                stacks.append(second)
    return minorities, matched


def best_slice_word(clauses, valid):
    """Fix the other two clause questions, then take the majority at each received name."""
    sites = sorted({abs(v) for row in clauses for v in row})
    best = dict.fromkeys(sites, 0)
    best_loss = len(omitted_rows(clauses, best))
    for axis in range(3):
        slices = defaultdict(Counter)
        for q, labels in valid:
            votes = slices[q[:axis]+q[axis+1:]]
            parity = 0
            for y in labels:
                parity ^= y
            for j, lit in enumerate(clauses[q[axis]]):
                votes[abs(lit)] += 1 if parity & (1 << (3*axis+j)) else -1
        for votes in slices.values():
            word = {v:int(votes[v] > 0) for v in sites}
            loss = len(omitted_rows(clauses, word))
            if loss < best_loss:
                best, best_loss = word, loss
            if not best_loss:
                return best
    return best


def decode_conflicting(clauses, answers):
    """Recover a scored candidate without any prior identification of the bad contexts."""
    if not clauses or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in clauses):
        raise ValueError("expected a nonempty proper ternary formula")
    buckets = defaultdict(lambda: defaultdict(list))
    valid = []
    for q, labels in answers.items():
        try:
            check_reply(clauses, q, labels, 3, 3)
        except (ListPromiseError, TypeError):
            continue
        i = len(valid)
        valid.append((q, labels))
        for key, mask in named_reports(clauses, q, labels, (1,2)):
            buckets[key][mask].append(i)
    mode, matching = conflict_covers(buckets)
    cover = min((mode, matching), key=len)
    clean = {q:labels for i,(q,labels) in enumerate(valid) if i not in cover}
    word = min((seven_form_word(clauses, clean), best_slice_word(clauses, valid)),
               key=lambda x: len(omitted_rows(clauses, x)))
    return word, (len(valid), len(mode), len(matching), len(clean))


def incidence_disagreements(clauses, answers, arities=(1,2,3)):
    """Exact conditional disagreement for two independent reports sharing the indexed sites."""
    counts = defaultdict(Counter)
    for question, labels in answers.items():
        for key, mask in named_reports(clauses, question, labels, arities):
            counts[key][mask] += 1
    totals = Counter()
    samples = Counter()
    for (axes, _), row in counts.items():
        size = sum(row.values())
        samples[axes] += size
        totals[axes] += Fraction(size*size-sum(n*n for n in row.values()), size)
    return {axes:value/samples[axes] for axes,value in totals.items()}
