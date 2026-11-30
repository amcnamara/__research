"""Build a four-copy supported 2+3 packet and audit the readers in fresh receiver processes."""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
from random import Random
from struct import Struct
from time import perf_counter
import json
import subprocess
import sys
import tempfile

from binary_low_services_on_numbered_sat import BinaryLowSource, binary_low_numbered_word, binary_low_old_word
from check_sat_loss_at_five_row_junctions import print_native
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_folded_sat_domains_after_support_erasing_trims import retained_numbered_word
from reading_union_labels_on_punctured_folded_sat_scopes import overlap_numbered_word
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from setting_matched_sites_last_on_numbered_folded_sat import matching_last_old_word


ROW = Struct("<iii")


def old_formula():
    # One old site per edge of K3,3, with lows on rows of the 3-by-3 incidence table.
    lows = [(tuple(1+3*i+j for j in range(3)), (0, 4)) for i in range(3)]
    highs = [(tuple(1+3*i+j for i in range(3)), holes)
             for j, holes in enumerate(((5, 6, 7), (5, 6, 7), (1, 2, 7)))]
    rows = [tuple(-v if hole & (1 << j) else v for j, v in enumerate(scope))
            for scope, holes in lows + highs for hole in holes]
    lists = {tuple(i for i, row in enumerate(rows) if v in tuple(map(abs, row))) for v in range(1, 10)}
    assert len(rows) == 15 and len(lists) == 9 and {len(x) for x in lists} == {5}
    return rows


def trim_reach_controls(rows):
    # At site 1 the counts 3 versus 2 give the smallest possible nonzero dictator-arm surplus.
    holes = [sum((x < 0) << j for j, x in enumerate(row)) for row in rows]
    unsigned = [tuple(map(abs, row)) for row in rows]
    incidences = [(i, scope.index(1)) for i, scope in enumerate(unsigned) if 1 in scope]
    counts = Counter((holes[i] >> axis) & 1 for i, axis in incidences)
    assert counts == {0: 3, 1: 2}
    selected = (0, 3, 8, 13)
    options = [tuple(holes[i] for i, s in enumerate(unsigned) if s == unsigned[t]) for t in selected]

    def domain(corners):
        return sum(1 << (a+8*b+64*c+512*d) for a, b, c, d in product(range(8), repeat=4)
                   if a != corners[0] and b != corners[1] and c != corners[2] and d != corners[3])

    chosen = tuple(holes[t] for t in selected)
    physical = domain(chosen)
    high = physical.bit_length() - 1
    optional = [z for z in range(4096) if physical & (1 << z) and z & 1]
    assert len(optional) == 4 * 343
    z = next(i for i in optional if i != high)
    a = physical ^ (1 << high)
    g2 = a ^ physical ^ (1 << z)
    b = min(g2, physical ^ g2)
    assert a < physical ^ a and a ^ b == 1 << z
    compared = 0
    for corners in product(*options):
        if corners != chosen:
            alternative = domain(corners)
            assert (physical & ~alternative).bit_count() >= 343
            assert a & ~alternative and b & ~alternative
            compared += 1
    for mask in (a, b):
        fibers = Counter(i % 8 for i in range(4096) if mask & (1 << i))
        assert any(0 < size < 343 for size in fibers.values())
    delta = Fraction(1, 1 << 25)
    assert 5 * delta**342 < 1 - delta**343
    assert Fraction(1080, 1 << 2400) < Fraction(1, 4)
    print("Actual heavy-arm occurrences, alternative domains excluding both masks, optional labels",
          sorted(counts.items()), compared, len(optional), flush=True)


def support_inventory(rows):
    rng = Random(27019)
    holes = [sum((x < 0) << j for j, x in enumerate(row)) for row in rows]
    frozen = (holes[3], holes[8], holes[13])
    cylinders = []
    for x in range(8):
        cylinders.append(sum(1 << (x+8*a+64*b+512*c)
                             for a, b, c in product(range(8), repeat=3)
                             if a != frozen[0] and b != frozen[1] and c != frozen[2]))
    domains = [sum(cylinders[x] for x in range(8) if x != hole) for hole in holes]
    assert all(domain.bit_count() == 7**4 for domain in domains)
    banks = {v: ([], []) for v in range(1, 10)}
    private_masks = {}
    tag_scope = {}
    for c, (row, hole) in enumerate(zip(rows, holes)):
        masks = [0, 0, 0]
        for x in range(8):
            if x == hole:
                continue
            first_true = next(j for j in range(3) if (x ^ hole) & (1 << j))
            for j, bit in enumerate(((0, 0, 1), (0, 1, 1), (0, 1, 0))[first_true]):
                if bit:
                    masks[j] |= cylinders[x]
        for j, lit in enumerate(row):
            private_masks[c, j] = masks[j]
            tag_scope[c, j] = c
            arm = 1 ^ int(lit < 0)
            banks[abs(lit)][arm].append(((c, j), (c, (j+1) % 3), c, j, None))

    for v, arms in banks.items():
        c = next(i for i, row in enumerate(rows) if v in tuple(map(abs, row)))
        axis = tuple(map(abs, rows[c])).index(v)
        for b, arm in enumerate(arms):
            forced = sum(cylinders[x] for x in range(8)
                         if x != holes[c] and (1 ^ ((x >> axis) & 1)) == b)
            num_pads = 15 - len(arm)
            for r in range(num_pads):
                a, d = (v, b, r, 0), (v, b, r, 1)
                private_masks[a], private_masks[d] = 0, forced
                tag_scope[a] = tag_scope[d] = c
                arm.append((a, d, c, axis, r % 2))
            rng.shuffle(arm)

    tags = sorted(private_masks)
    assert len(tags) == 495 < 512
    names = dict(zip(tags, rng.sample(range(1, len(tags)+1), len(tags)), strict=True))
    gauges = {t: rng.getrandbits(1) for t in tags}
    frames = []
    forced_checks = 0
    for v, arms in banks.items():
        frame = []
        for b, arm in enumerate(arms):
            for a, d, c, axis, pad_sign in arm:
                domain = domains[c]
                forced = sum(cylinders[x] for x in range(8)
                             if x != holes[c] and (1 ^ ((x >> axis) & 1)) == b)
                difference = private_masks[a] ^ private_masks[d]
                assert difference not in (0, domain) and difference & forced == forced
                assert tag_scope[a] == tag_scope[d] == c and abs(rows[c][axis]) == v
                forced_checks += domain.bit_count()
                reverse = rng.getrandbits(1)
                for t in (a, d):
                    mask = private_masks[t]
                    canonical_flip = int(mask > domain ^ mask)
                    if pad_sign is not None:
                        gauges[t] = canonical_flip ^ reverse ^ pad_sign
                    neg = canonical_flip ^ reverse ^ gauges[t]
                    frame.append(-names[t] if neg else names[t])
        assert len(frame) == len(set(map(abs, frame))) == 60
        frames.append((tuple(frame), tuple(-i for i in frame)))
    rng.shuffle(frames)
    return [f for pair in frames for f in pair], forced_checks


def file_digest(path):
    return sha256(path.read_bytes()).hexdigest()


def conditional_controls():
    faces = involutions = 0
    for width in range(4, 9):
        for masks in ((0, 0, 0, 0), (0, 1, 0, 2), (0, 1, 2, 3)):
            supports = defaultdict(set)
            last = Counter()
            for indices in permutations(range(width), 4):
                roster = frozenset(zip(masks, indices, strict=True))
                for x in roster:
                    supports[roster - {x}].add(x)
                if indices[:3] == (0, 1, 2):
                    last[indices[-1]] += 1
            assert set(last.values()) == {1} and len(last) == width - 3
            assert min(map(len, supports.values())) >= width - 3
            faces += len(supports)
    for labels in range(3, 10):
        full = (1 << labels) - 1
        masks = range(1 << (labels - 1))
        for forced in range(1, full):
            pairs = set()
            for x in masks:
                y = min(x ^ forced, x ^ forced ^ full)
                assert x != y
                pairs.add(tuple(sorted((x, y))))
            assert 2 * len(pairs) == len(masks)
            involutions += 1
    print("Four-slot face completions and folded forced-set matchings", faces, involutions, flush=True)


def emit(folder):
    conditional_controls()
    old = old_formula()
    trim_reach_controls(old)
    inventory, tested = support_inventory(old)
    lift = SocketLift(inventory, 32, 64, Random(41719), by_sign=True)
    base = ordinary_rows(tuple(lift.materialize()))
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(base, decorated)
        rng = Random(39839 + decorated)
        printed = [tuple(rng.sample(row, 3)) for block in blocks for row in block]
        rng.shuffle(printed)
        path = folder / ("decorated.rows" if decorated else "bare.rows")
        with path.open("wb") as stream:
            for row in printed:
                stream.write(ROW.pack(*row))
        reports.append((len(printed), file_digest(path)))
    print("Producer (old clauses, prototypes, checked support entries, ordinary clauses, files)",
          len(old), len(inventory), tested, len(base), reports, flush=True)


def native_score(printed, names, word):
    if set(word) != names or any(bit not in (0, 1) for bit in word.values()):
        raise AssertionError("returned word does not supply one Boolean value per received name")
    # Work directly on the received signed integers with no path decoder or source loss call.
    positive = {v for v in names if word[v]}
    return sum(not any((lit > 0) == (abs(lit) in positive) for lit in row) for row in printed)


def quotient_contexts(printed):
    """Measure available unsigned 59-slot completions on each received quotient."""
    source, _ = record_from_native(printed)
    summaries = []
    for length, quotient in full_block_quotients(source, block_lengths(len(source.stars))):
        frames = defaultdict(set)
        adjacency = defaultdict(set)
        for pivot, a, b in quotient.rows:
            s, t = abs(a), abs(b)
            frames[abs(pivot)].update((s, t))
            adjacency[s].add(t)
            adjacency[t].add(s)
        neighborhoods = {frozenset(s) for s in frames.values()}
        assert all(len(s) == 60 for s in neighborhoods)
        contexts = defaultdict(set)
        for star in neighborhoods:
            for x in star:
                contexts[star - {x}].add(x)
        sizes = Counter()
        todo = set(adjacency)
        while todo:
            pending = [todo.pop()]
            size = 0
            while pending:
                x = pending.pop()
                size += 1
                for y in adjacency[x]:
                    if y in todo:
                        todo.remove(y)
                        pending.append(y)
            sizes[size] += 1
        summaries.append((length, len(adjacency), len(neighborhoods), len(contexts),
                          max(map(len, contexts.values())), dict(sorted(sizes.items()))))
    return summaries


class PublicTrace:
    """Observe selected Python call/return/exception events without modifying reader functions."""

    selected = {
        "record_from_native", "overlap_numbered_word", "named_two_sat", "retained_numbered_word",
        "closest_numbered_word", "full_block_quotients", "complete_literal_word", "lift_literal_word",
        "retained_primary_word", "primary_exterior", "remove_indices", "match_signed_links",
        "identify_supports", "retained_relations", "punctured_domain_relations", "recover_original",
        "binary_low_old_word", "read_triangle_clauses", "two_mode_word", "exterior_at_selectors",
        "last_matching_assignment",
    }

    def __init__(self):
        self.calls = Counter()
        self.errors = Counter()
        self.lengths = []
        self.fixed = []
        self.costs = []
        self.services = []
        self.fits = []

    def start(self, frame, event, arg):
        name = frame.f_code.co_name
        if event == "call" and (name in self.selected or frame.f_code is BinaryLowSource.fit.__code__):
            frame.f_trace_lines = False
            if name != "full_block_quotients":
                self.calls[name] += 1
            return self.watch

    def watch(self, frame, event, arg):
        name = frame.f_code.co_name
        if event == "exception" and name in {"remove_indices", "match_signed_links", "identify_supports",
                                             "punctured_domain_relations", "recover_original",
                                             "read_triangle_clauses"}:
            self.errors[name + ": " + str(arg[1])] += 1
        if event == "return":
            if name == "full_block_quotients" and isinstance(arg, tuple):
                self.lengths.append(arg[0])
            elif name == "named_two_sat":
                self.fixed.append(arg is not None)
            elif name in {"complete_literal_word", "lift_literal_word"} and isinstance(arg, tuple):
                self.costs.append([name, arg[1]])
            elif name == "read_triangle_clauses" and isinstance(arg, tuple):
                self.services.append(sum(arg[0].values()))
            elif frame.f_code is BinaryLowSource.fit.__code__ and arg is not None:
                self.fits.append((arg.forks, arg.three_modes, arg.optimum_proved, arg.failed))
        return self.watch

    def summary(self):
        return {"calls": dict(self.calls), "errors": dict(self.errors), "quotients": self.lengths,
                "fixed": self.fixed, "old_rows": self.services, "service_fits": self.fits,
                "completion_counts": dict(Counter(f"{name} at {cost}" for name, cost in self.costs))}


def receive(path, repetitions):
    raw = path.read_bytes()
    printed = tuple(ROW.iter_unpack(raw))
    del raw
    names = {abs(v) for row in printed for v in row}
    calls = {
        "composed": lambda: overlap_numbered_word(printed, repetitions, binary_low_old_word),
        "common labels": lambda: retained_numbered_word(printed, binary_low_old_word),
        "service before union": lambda: binary_low_numbered_word(printed),
        "supported triangles": lambda: numbered_triangle_services(printed),
        "matching on triangles": lambda: numbered_triangle_services(printed, matching_last_old_word),
    }
    print("Receiver", file_digest(path), len(printed), len(names), flush=True)
    digests = {}
    traces = {}
    reached = {}
    for label, call in calls.items():
        trace = PublicTrace()
        sys.settrace(trace.start)
        try:
            result = call()
        finally:
            sys.settrace(None)
        if isinstance(result, tuple):
            word, claimed = result
            costs = (native_score(printed, names, word),)
            words = (word,)
            assert costs == (claimed,)
        else:
            assert result is not None
            words = result.words
            costs = tuple(native_score(printed, names, word) for word in words)
            assert costs == result.costs
        ordered = sorted(names)
        digests[label] = [sha256(bytes(w[v] for v in ordered)).hexdigest() for w in words]
        traces[label] = trace
        reached[label] = costs
        print(label, costs, digests[label], json.dumps(trace.summary(), sort_keys=True), flush=True)
        if label in {"composed", "supported triangles"}:
            start = perf_counter()
            untraced = call()
            elapsed = perf_counter() - start
            plain_words = (untraced[0],) if isinstance(untraced, tuple) else untraced.words
            assert all(first == second for first, second in zip(words, plain_words, strict=True))
            print("Normal public call in seconds", label, round(elapsed, 3), flush=True)

    # All expected observations are compared only after the public reader calls and literal scores.
    assert reached == {"composed": (3712,), "common labels": (3712,), "service before union": (3712,),
                       "supported triangles": (0, 0), "matching on triangles": (32, 32)}
    assert digests["composed"] == digests["common labels"] == digests["service before union"]
    full = traces["composed"]
    assert full.fixed == [False, False] and full.lengths == [2, 32, 16, 8, 4, 1] * 2
    assert full.errors == {"remove_indices: missing cooccurrences do not define at least three index classes": 12}
    assert not any(full.calls[key] for key in ("identify_supports", "recover_original",
                                               "punctured_domain_relations", "binary_low_old_word"))
    thin = traces["supported triangles"]
    assert thin.lengths == [2] and thin.services == [15] and len(thin.fits) == 1
    assert thin.fits[0][-1] == 0
    contexts = quotient_contexts(printed)
    print("Divisor, types, distinct rosters, 59-name contexts, maximum alternatives, pair components",
          contexts, flush=True)
    true, = [s for s in contexts if s[0] == 32]
    assert true[1:] == (495, 9, 540, 1, {2: 225, 3: 15})


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--read":
        receive(Path(sys.argv[2]), int(sys.argv[3]))
    elif len(sys.argv) == 1:
        with tempfile.TemporaryDirectory(prefix="two-plus-three-reader-") as root:
            here = Path(__file__).resolve()
            subprocess.run([sys.executable, "-B", str(here), "--emit", root], check=True)
            for name in ("bare.rows", "decorated.rows"):
                subprocess.run([sys.executable, "-B", str(here), "--read", str(Path(root)/name), "4"],
                               check=True)
    else:
        raise SystemExit("use --emit DIRECTORY or --read NATIVE_ROW_FILE REPETITIONS")


if __name__ == "__main__":
    main()

