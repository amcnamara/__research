"""Recover an old word from partially answered, parity-compatible clause tuples."""

from collections import Counter
from itertools import product

from decoding_old_witnesses_from_short_odd_outer_lists import ListPromiseError, parity_set


def omitted_rows(clauses, word):
    return tuple(i for i, row in enumerate(clauses)
                 if not any(word[abs(v)] == (v > 0) for v in row))


def check_reply(clauses, question, labels, copies, cap):
    if len(question) != copies or any(type(i) is not int or not 0 <= i < len(clauses) for i in question):
        raise ListPromiseError("a question has an invalid old clause address")
    if len(labels) % 2 != 1 or len(labels) > cap or len(set(labels)) != len(labels):
        raise ListPromiseError("an answered question needs an odd set within its cap")
    for label in labels:
        if type(label) is not int or not 0 <= label < 1 << (3*copies):
            raise ListPromiseError("an answer is not a packed local assignment")
        for j, i in enumerate(question):
            if not any((label >> (3*j+h)) & 1 == (v > 0) for h, v in enumerate(clauses[i])):
                raise ListPromiseError("an answered label fails one of its clauses")


def singleton_words(clauses, answers, k, sites):
    words = [{} for _ in range(k)]
    for question, labels in answers.items():
        bits = 0
        for y in labels:
            bits ^= y
        for j, row in enumerate(question):
            for i, literal in enumerate(clauses[row]):
                v = abs(literal)
                b = (bits >> (3*j+i)) & 1
                if words[j].setdefault(v,b) != b:
                    raise ListPromiseError("inconsistent one-site parity answers")
    return [{v:word.get(v, 0) for v in sites} for word in words]


def anchor_bin(label, i, j):
    return ((label >> i) & 1) | (((label >> (3+j)) & 1) << 1)


def solve_at_cap(clauses, answers, k, sites, history):
    m = len(clauses)
    missing = m**k - len(answers)
    words = singleton_words(clauses, answers, k, sites)
    failures = [omitted_rows(clauses, word) for word in words]
    first = min(range(k), key=lambda j:len(failures[j]))
    if not failures[first] or k == 1:
        if len(failures[first])**k > missing:
            raise ListPromiseError("a singleton reply disagrees with its named old word")
        return words[first]
    failed_a, failed_b = set(failures[0]), set(failures[1])
    counts = Counter(q[:2] for q in answers if q[0] in failed_a and q[1] in failed_b)
    if not counts:
        # Every completion of each pair of failed clauses is erased.
        return words[first]
    chosen = max(counts, key=counts.get)
    section = {q[2:]:s for q, s in answers.items() if q[:2] == chosen}
    sample = next(iter(section.values()))
    for i, j in product(range(3), repeat=2):
        admissible = parity_set(anchor_bin(label, i, j) for label in sample)
        if len(admissible) == 3:
            break
    else:
        raise ListPromiseError("two failed clauses with singleton pair projections need seven labels")
    branch = min(admissible)
    conditional = {}
    for q, labels in section.items():
        if parity_set(anchor_bin(y,i,j) for y in labels) != admissible:
            raise ListPromiseError("the named anchor has inconsistent two-site projections")
        new = tuple(sorted(parity_set(y >> 6 for y in labels if anchor_bin(y,i,j) == branch)))
        if len(new) % 2 != 1 or len(new) > k-2:
            raise ListPromiseError("conditioning failed to give a short odd list")
        conditional[q] = new
    if history is not None:
        history.append((k, missing, chosen, m**(k-2)-len(conditional), (i,j,branch)))
    conditioned = solve_at_cap(clauses, conditional, k-2, sites, history)
    word = min((words[first], conditioned), key=lambda w:len(omitted_rows(clauses, w)))
    if len(omitted_rows(clauses, word))**k > missing:
        raise ListPromiseError("the extracted word exceeded the integer erasure bound")
    return word


def decode_erased(clauses, copies, cap, answers, history=None):
    """Return an assignment of fractional loss at most (erased fraction)^(1/cap).

    The answered lists must agree after parity projection to each common
    subtuple of variable names. No entry or left table is required at an erasure.
    """
    if type(copies) is not int or type(cap) is not int or cap not in (1, 3, 5) or copies < cap:
        raise ValueError("expected at least as many copies as the cap 1, 3, or 5")
    clauses = tuple(tuple(row) for row in clauses)
    if not clauses or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in clauses):
        raise ValueError("expected a nonempty proper ternary formula")
    sites = tuple(sorted({abs(v) for row in clauses for v in row}))
    for q, labels in answers.items():
        check_reply(clauses, q, labels, copies, cap)
    if not answers:
        return dict.fromkeys(sites, 0)
    if copies > cap:
        suffixes = Counter(q[cap:] for q in answers)
        suffix = max(suffixes, key=suffixes.get)
        keep = (1 << (3*cap)) - 1
        section = {q[:cap]:tuple(sorted(parity_set(y & keep for y in labels)))
                   for q,labels in answers.items() if q[cap:] == suffix}
    else:
        section = answers
    return solve_at_cap(clauses, section, cap, sites, history)


def seven_form_word(clauses, answers):
    """Score the fourteen two-copy words reconstructed at each violated anchor clause."""
    from collections import defaultdict

    best = decode_erased(clauses, 3, 3, answers)
    best_cost = len(omitted_rows(clauses, best))
    if not best_cost:
        return best
    sites = tuple(sorted({abs(v) for row in clauses for v in row}))
    base = singleton_words(clauses, answers, 3, sites)
    for anchor in range(3):
        other = tuple(j for j in range(3) if j != anchor)
        failed = set(omitted_rows(clauses, base[anchor]))
        by_row = defaultdict(list)
        for q, labels in answers.items():
            if q[anchor] in failed:
                by_row[q[anchor]].append((q,labels))
        for r in failed:
            default = sum(base[anchor][abs(v)] << i for i, v in enumerate(clauses[r]))
            candidates = {(j,form):{} for j in other for form in range(1,8)}
            for q, labels in by_row[r]:
                start = [((y >> (3*anchor)) & 7) ^ default for y in labels]
                for form in range(1,8):
                    bits = 0
                    for delta, y in zip(start, labels):
                        if (form & delta).bit_count() % 2 == 0:
                            bits ^= y
                    for j in other:
                        part = candidates[j,form]
                        for i, v in enumerate(clauses[q[j]]):
                            bit = (bits >> (3*j+i)) & 1
                            if part.setdefault(abs(v), bit) != bit:
                                raise ListPromiseError("a partial linear filter has inconsistent named bits")
            for (j, _), part in candidates.items():
                word = {v:part.get(v, base[j][v]) for v in sites}
                cost = len(omitted_rows(clauses, word))
                if cost < best_cost:
                    best, best_cost = word, cost
            if not best_cost:
                return best
    return best
