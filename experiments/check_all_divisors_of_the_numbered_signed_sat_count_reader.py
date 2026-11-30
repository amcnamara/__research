"""Trace the production count reader on signed numbered inputs, including an earlier divisor."""

from collections import Counter
from contextlib import ExitStack
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import sys
from unittest.mock import patch

import charged_quartet_cuts_on_expanding_sat_sources as closest_reader
import merging_differently_trimmed_queries_on_twin_sat_sites as twin_reader
import reading_folded_sat_domains_after_support_erasing_trims as retained_reader
import reading_signed_counts_from_punctured_sat_banks as weighted_reader
import reading_union_labels_on_punctured_folded_sat_scopes as overlap_reader
from check_matched_last_words_on_two_scope_socket_prints import matched_native_control
from check_ordered_connected_words_from_weighted_signed_cuts import split_clone
from check_punctured_endpoint_counts_on_signed_sat_prints import measured_unmarked_source
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import balanced_fallback
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks, bank_scopes, selector_relations
from removing_copy_indices_from_complete_signed_stars import remove_indices


def balanced_columns():
    """Sixty ten-bit columns, balanced by rows; each two realize all four bit pairs."""
    all_masks = set(range(1 << 10))
    columns = []
    for mask in sorted(all_masks):
        if mask not in all_masks or mask.bit_count() != 5:
            continue
        orbit = {((mask << j) | (mask >> (10-j))) & 1023 for j in range(10)}
        opposite = {m ^ 1023 for m in orbit}
        all_masks.difference_update(orbit | opposite)
        if len(orbit) == 10 and orbit.isdisjoint(opposite):
            columns.extend(sorted(orbit))
            if len(columns) == 60:
                break
    assert len(columns) == 60
    assert all(sum(m >> j & 1 for m in columns) == 30 for j in range(10))
    assert all(a & b and a & ~b and b & ~a and 1023 & ~(a | b)
               for a, b in combinations(columns, 2))
    return columns


def indexed_stars(*, homogeneous=False):
    """Every central injection and each of its sixty replacements by index zero."""
    columns = balanced_columns()
    # Prescribe a four-sign contradiction independently in each bank. Both marked
    # ordered pairs have type zero then type one in at least four central stars.
    forced = []
    used = set()
    for i, a in enumerate(columns, 1):
        for j, b in enumerate(columns, 1):
            rounds = tuple(t for t in range(10) if not (a >> t & 1) and b >> t & 1)
            if len(rounds) >= 4 and i not in used and j not in used:
                forced.append((i, j, rounds[:4]))
                used.update((i, j))
                break
        if len(forced) == 2:
            break
    assert len(forced) == 2
    for t in range(10):
        kinds = {i: m >> t & 1 for i, m in enumerate(columns, 1)}
        left, right = [sorted(i for i, k in kinds.items() if k == bit) for bit in (0, 1)]
        pinned = [(bank, i, j, rounds.index(t)) for bank, (i, j, rounds) in enumerate(forced)
                  if t in rounds]
        for _, i, j, _ in pinned:
            left.remove(i)
            right.remove(j)
        other = iter(zip(left, right, strict=True))
        placed = {15*bank: (i, j, signs) for bank, i, j, signs in pinned}
        pairs = []
        for k in range(30):
            if k in placed:
                pairs.append(placed[k])
            else:
                i, j = next(other)
                if homogeneous:
                    phase = placed.get(15*(k//15), (0, 0, t % 4))[2]
                    signs = phase ^ (3 * (k % 2))
                else:
                    signs = (2 * (k % 2)) ^ (3 if k in (2, 16) else 0)
                pairs.append((i, j, signs))
        for omitted in range(61):
            def signed(i, sign):
                site = 1 + 2*(0 if i == omitted else i) + kinds[i]
                return -site if sign else site

            yield tuple((1 if k < 15 else -1, signed(i, signs & 1), signed(j, signs >> 1))
                        for k, (i, j, signs) in enumerate(pairs))


def numbered_fixture(copies, *, homogeneous=False):
    stars = tuple(indexed_stars(homogeneous=homogeneous))
    start = 1 + max(abs(v) for star in stars for _, a, b in star for v in (a, b))
    return tuple((p * (start + i*copies + copy) * (-1 if copy % 2 else 1), a, b)
                 for i, star in enumerate(stars) for copy in range(copies) for p, a, b in star)

class EntryTrace:
    """Count calls without retaining the received clauses or altering their return values."""

    def __init__(self):
        self.stage = None
        self.candidate = None
        self.divisors = {}
        self.calls = Counter()
        self.events = {}
        self.count_inputs = []
        self.domain_results = {}
        self.word_hash = None

    def observe(self, stack):
        def replace(module, name, wrapper):
            old = getattr(module, name)
            stack.enter_context(patch.object(module, name, wrapper(old)))

        def numbered(stage):
            def wrap(old):
                def run(*args, **kwargs):
                    self.stage = stage
                    self.divisors[stage] = []
                    return old(*args, **kwargs)
                return run
            return wrap

        def quotients(old):
            def run(source, lengths):
                for length, quotient in old(source, lengths):
                    self.candidate = (self.stage, length)
                    self.divisors[self.stage].append(length)
                    yield length, quotient
            return run

        def count(name):
            def wrap(old):
                def run(*args, **kwargs):
                    self.calls[name] += 1
                    return old(*args, **kwargs)
                return run
            return wrap

        def aliases(old):
            def run(*args, **kwargs):
                groups = old(*args, **kwargs)
                self.events[self.candidate] = (groups.parent_events, groups.child_events,
                                               groups.pure_events, len(groups.fresh_laws))
                return groups
            return run

        def domains(old):
            def run(supports, repetitions):
                try:
                    result = old(supports, repetitions)
                except ValueError as exc:
                    self.domain_results[self.candidate] = str(exc)
                    raise
                self.domain_results[self.candidate] = tuple(len(words) for _, words in result[0])
                return result
            return run

        def counts(old):
            def run(original, laws, relations, union, *, max_removed):
                self.count_inputs.append((self.candidate, len(laws), max_removed.bit_length()))
                return old(original, laws, relations, union, max_removed=max_removed)
            return run

        for stage, reader in (("retained", retained_reader), ("overlap", overlap_reader),
                              ("twin", twin_reader), ("weighted", weighted_reader)):
            replace(reader, "closest_numbered_word", numbered(stage))
        replace(closest_reader, "full_block_quotients", quotients)
        replace(closest_reader, "complete_literal_word", count("private completions"))
        replace(overlap_reader, "named_two_sat", count("fixed-bank SCC"))
        replace(retained_reader, "remove_indices", count("index attempts"))
        replace(retained_reader, "match_signed_links", count("signed link attempts"))
        for reader in (twin_reader, weighted_reader):
            replace(reader, "oriented_alias_classes", aliases)
        for reader in (overlap_reader, twin_reader, weighted_reader):
            replace(reader, "punctured_domain_relations", domains)
        replace(weighted_reader, "occurrence_counts", counts)


def received_rows(raw, decorated):
    """Reorder numbered clauses and literal positions without giving the reader a chart."""
    _, _, blocks = print_native(raw, decorated)
    ordered = [tuple(row[1:])+tuple(row[:1]) for block in blocks for row in reversed(block)]
    return ordered[1::2] + ordered[0::2]


def traced_entry(printed, repetitions=4, *, check_word=None):
    trace = EntryTrace()
    with ExitStack() as stack:
        trace.observe(stack)
        word, claimed = weighted_reader.occurrence_weighted_numbered_word(printed, repetitions)
    names = {abs(lit) for row in printed for lit in row}
    assert word.keys() == names and all(value in (0, 1) for value in word.values())
    score = sum(not any((lit > 0) == bool(word[abs(lit)]) for lit in row) for row in printed)
    assert claimed == score
    if check_word is not None:
        check_word(word)
    trace.word_hash = sha256(bytes(word[n] for n in sorted(names))).hexdigest()
    return score, trace


def verify_constant_word(word, raw, decorated):
    """Check every returned coordinate independently against the all-zero exterior."""
    sites = {abs(n) for row in raw for n in row[1:]}
    assert all(word[n] == 0 for n in sites)
    for start in range(0, len(raw), 30):
        star = raw[start:start+30]
        losses = [sum(a > 0 and b > 0 and (p < 0) == bit for p, a, b in star)
                  for bit in (0, 1)]
        assert word[abs(star[0][0])] == losses.index(min(losses))
    anchor = max(abs(n) for row in raw for n in row) + 1
    assert word[anchor] == 0
    step = 4 if decorated else 3
    stride = 3*step + 1
    for i, row in enumerate(raw):
        truth = [bool(word[abs(lit)]) == (lit > 0) for lit in row]
        for j in range(3):
            start = anchor + i*stride + j*step
            assert word[start+1] == any(truth[:j+1])
            assert word[start+2] == word[start+3] == 1
            if decorated:
                assert word[start+4] == (not any(truth[:j]))
        assert word[anchor+(i+1)*stride] == 0


def trace_fixture(homogeneous, copies, decorated, repetitions=4):
    raw = numbered_fixture(copies, homogeneous=homogeneous)
    printed = received_rows(raw, decorated)
    score, trace = traced_entry(printed, repetitions,
                                check_word=lambda word: verify_constant_word(word, raw, decorated))
    print("Indexed stars", homogeneous, copies, decorated, len(printed), score, trace.word_hash,
          trace.calls, trace.divisors.get("weighted"), trace.events.get(("weighted", 2)),
          trace.count_inputs, trace.domain_results.get(("weighted", 2)), flush=True)
    return score, trace


def local_laws():
    smallest_full_scope = 1 << (7**4 - 1)
    if sys.implementation.name == "cpython" and sys.maxsize < smallest_full_scope:
        try:
            len(range(smallest_full_scope))
        except OverflowError:
            pass
        else:
            raise AssertionError("an oversized CPython scope supplied a length")
    results = []
    for homogeneous in (False, True):
        raw = numbered_fixture(1, homogeneous=homogeneous)
        indices = remove_indices(closest_reader.signed_bank_weights(raw), omit_connectors=False,
                                 match_names=retained_reader.match_signed_links)
        assert len(indices.signed_name) == 122
        assert len({abs(v) for v in indices.signed_name.values()}) == 2
        observed = ObservedBanks.from_signed_stars(indices.weights)
        groups = twin_reader.oriented_alias_classes(observed, 5, Fraction(1, 8*5**4))
        domains = [len(sites) for sites, _, _ in bank_scopes(groups.fresh_laws)[1]]
        result = (groups.parent_events, groups.child_events, groups.pure_events,
                  len(groups.fresh_laws), domains)
        assert result == ((4, 4, 4, 4, [2]) if homogeneous else (36, 49, 0, 0, []))
        results.append(result)

    class NoExponent(int):
        def __rpow__(self, other):
            raise AssertionError("empty input reached a repetition-dependent power")

    try:
        overlap_reader.punctured_domain_relations({}, NoExponent(270))
    except ValueError as error:
        assert str(error) == "no right mask domain remains"
    else:
        raise AssertionError("empty input supplied a purported right domain")
    feasible = {(frozenset({(1, 2, 0)}), frozenset({(1, 2, 1)}))}
    _, relations = selector_relations(feasible)
    assert [len(words) for _, words in relations] == [2]
    try:
        overlap_reader.punctured_domain_relations(feasible, 270)
    except ValueError as error:
        assert str(error) == "incomplete right mask domain"
    else:
        raise AssertionError("two sites passed the full-domain requirement")
    return results


def checked_indexed_entry(homogeneous, decorated):
    cost, trace = trace_fixture(homogeneous, 4, decorated, 270)
    assert cost == (7076 if homogeneous else 14884)
    hashes = {
        (False, False): "b39474daaa96ace9f28b6542b45e20240e6584be982f2268f9318013d4146dca",
        (False, True): "6133f745edc9d80bb9f60af3fc185786437682acc4a00f55d1b959b26d550417",
        (True, False): "1e47bedfb138f205f841df95334a6ca451e9e993fbdaec6225154bfbc38f4066",
        (True, True): "a3ca2cafce08b96cece0106c2d7f54674ffab0d130423f0d1350a3563d2a38b7",
    }
    assert trace.word_hash == hashes[homogeneous, decorated]
    assert trace.calls == {"fixed-bank SCC": 2, "index attempts": 12,
                           "signed link attempts": 12, "private completions": 4}
    assert trace.divisors == dict.fromkeys(("retained", "overlap", "twin", "weighted"), [2, 4, 1])
    expected = (4, 4, 4, 4) if homogeneous else (36, 49, 0, 0)
    assert all(trace.events[stage, length] == expected
               for stage in ("twin", "weighted") for length in (2, 4, 1))
    reason = "incomplete right mask domain" if homogeneous else "no right mask domain remains"
    assert all(trace.domain_results[stage, length] == reason
               for stage in ("twin", "weighted") for length in (2, 4, 1))
    assert not trace.count_inputs


def archived_controls():
    raw = numbered_rows(path_inventory(2, 3, seed=7411), 4)
    hidden, lengths = split_clone(raw)
    assert lengths == [(2, False, 136), (4, True, 135)]

    def checked(printed):
        cost, trace = traced_entry(printed, 270)
        assert cost == 0 and trace.calls == {"fixed-bank SCC": 1}
        assert not trace.divisors and not trace.count_inputs
        return len(printed), cost

    reports = {}
    for case, rows in (("hidden clone", hidden), ("fixed fallback", tuple(balanced_fallback(60)))):
        reports[case] = [checked(received_rows(rows, fmt)) for fmt in (False, True)]
    offset = 1 << 160
    sparse = [tuple((offset+abs(v)) * (1 if v > 0 else -1) for v in row) for row in hidden]
    reports["sparse clone"] = [checked(received_rows(sparse, fmt)) for fmt in (False, True)]
    rules, inverse, _ = measured_unmarked_source(6, False)
    reports["held-out"] = []

    def observe(printed):
        reports["held-out"].append(checked(printed))

    _, _, paired = matched_native_control(rules, inverse, inspect_print=observe)
    assert [entry[2] for entry in paired] == [(0, 0, 960, 960)] * 2
    assert reports["held-out"] == [(72960, 0), (96000, 0)]
    return reports


if __name__ == "__main__":
    print("Projected law counts and right-scope sizes", local_laws(), flush=True)
    print("Prior native entry points", archived_controls(), flush=True)
    for sign_mode in (False, True):
        for printer in (False, True):
            checked_indexed_entry(sign_mode, printer)
