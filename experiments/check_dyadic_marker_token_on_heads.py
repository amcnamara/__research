"""Check the scan/hop register interface and the completed native orientation law."""

from collections import defaultdict
from fractions import Fraction as F
from random import Random

from alternating_heads_in_native_phases import AlternatingHeadCycle
from check_sat_loss_at_five_row_junctions import print_native
from dyadic_marker_token_on_heads import (
    DyadicMarkerCycle, NativeDyadicTokenCompiler, ReflectedDyadicMarkerCycle,
)
from equivariant_sparse_markers import markers


def mask(bits):
    return sum(int(bit) << i for i, bit in enumerate(bits))


def unpack(word, k):
    return tuple(word >> i & 1 for i in range(k))


def unpack_bank(state, wires, k):
    return tuple(sum((state[wire] >> i & 1) << j for j, wire in enumerate(wires))
                 for i in range(k))


def previous_segments(k, window, marks, diff, ids):
    """Look strictly left: a mark's own predecessor can be itself after a full turn."""
    previous, segment, distance = [], [], []
    for i in range(k):
        parity = 0
        for d in range(1, window+1):
            here = (i-d) % k
            parity ^= diff >> here & 1  # edge leaving here
            if marks >> here & 1:
                previous.append(ids[here])
                segment.append(parity)
                distance.append(d)
                break
        else:
            previous.append(0)
            segment.append(0)
            distance.append(0)
    return tuple(previous), mask(segment), tuple(distance)


def check_scan_interface(circuit, state, candidates, leaders, values, differences, ids):
    """Check only the inputs used by the inherited hop, not scanner-private history."""
    k = circuit.k
    marks = candidates | leaders
    previous, segment, distance = previous_segments(k, circuit.window, marks, differences, ids)
    assert state["mark"] == marks and state["found"] == mask(bool(d) for d in distance)
    assert unpack_bank(state, circuit.identifier, k) == tuple(ids)
    saved = unpack_bank(state, circuit.previous_id, k)
    for i, d in enumerate(distance):
        if d:
            assert saved[i] == previous[i] and not ((state["segment"] ^ segment) >> i & 1)
    assert state["orient"] == leaders & values
    assert unpack_bank(state, circuit.stamp, k) == unpack(leaders, k)
    assert not any(state[name] for name in (
        "output", "take", "sender", "sending_bit", "present", "message_value",
        "reached", "value", *circuit.message_id, *circuit.scratch))
    return distance


def direct_heads(k, root, root_value, differences):
    """Integrate forward from the leader, assigning its own output on the final return."""
    value, output = root_value, 0
    for step in range(k):
        before = (root+step) % k
        after = (before+1) % k
        value ^= differences >> before & 1
        output |= value << after
    return output


def check_hops(circuit, state, hop_gates, root, values, differences, ids):
    """At a successful routing configuration each gap receives exactly once."""
    k, marks = circuit.k, state["mark"]
    marked = sorted((i for i in range(k) if marks >> i & 1), key=lambda i: (i-root) % k)
    assert marked[0] == root and len(marked) <= circuit.hops
    value = values >> root & 1
    stamps = [int(i == root) for i in range(k)]
    orient = value << root
    output = 0
    for j, gates in enumerate(hop_gates):
        circuit.evaluate(gates, state)
        if j < len(marked):
            first, last = marked[j], marked[(j+1) % len(marked)]
            length = (last-first) % k or k
            for step in range(length):
                i = (first+step) % k
                value ^= differences >> i & 1
                output |= value << ((i+1) % k)
            if last != root:
                stamps[last] = j+2
                orient |= value << last
        assert state["output"] == output and state["orient"] == orient
        assert unpack_bank(state, circuit.stamp, k) == tuple(stamps)
        assert not any(state[name] for name in (
            "sender", "take", "sending_bit", "present", "message_value", "reached", "value",
            *circuit.message_id, *circuit.scratch))
    assert output == direct_heads(k, root, values >> root & 1, differences)
    assert unpack_bank(state, circuit.identifier, k) == tuple(ids)
    return output


def scan_regression(circuit, scan_gates=None):
    """Drop-in test for a replacement scan implementing the hop interface."""
    k = circuit.k
    gates = tuple(circuit.scan() if scan_gates is None else scan_gates)
    rng = Random(911+k)
    ids = list(range(k))
    rng.shuffle(ids)
    masks = [0, (1 << k)-1, 1, 1 << (k-1)]
    masks.extend(rng.getrandbits(k) for _ in range(8))
    for candidates in masks:
        leaders = 1 << rng.randrange(k)
        values, diff = rng.getrandbits(k), rng.getrandbits(k)
        state = circuit.initial(candidates, leaders, values, diff, ids)
        circuit.evaluate(gates, state)
        check_scan_interface(circuit, state, candidates, leaders, values, diff, ids)
    return len(masks)


def small_cycles():
    calls = prefixes = scan_tests = 0
    for k, length in ((4, 1), (6, 2)):
        c = DyadicMarkerCycle(k, length)
        assert c.window == min(k, 4*length-3)
        assert c.hops == min(k, 1+(12*k+length-1)//length)
        scans = tuple(c.scan())
        hops = [tuple(c.hop(t)) for t in range(1, c.hops+1)]
        full_hops = tuple(g for tape in hops for g in tape)
        scan_tests += scan_regression(c, scans)
        masks = {(1 << k)-1} if length == 1 else {
            mask(markers([unpack(raw, k)])) for raw in range(1 << k)
        }
        for index, candidates in enumerate(sorted(masks)):
            for diff in range(1 << k):
                root = (index+diff) % k
                leaders = 1 << root
                # Include a zero identifier and a high bit in another name.
                ids = [(j+index) % k for j in range(k)]
                ids[1] += 1 << (len(c.identifier)-1)
                values = (1 << k)-1 if diff % 3 else 0
                state = c.initial(candidates, leaders, values, diff, ids)
                c.evaluate(scans, state)
                distances = check_scan_interface(c, state, candidates, leaders, values, diff, ids)
                assert min(distances) > 0
                assert c.successful(candidates, leaders, diff, ids) == (diff.bit_count()%2 == 0)
                if diff in (0, 1, (1 << k)-1):
                    check_hops(c, state, hops, root, values, diff, ids)
                    prefixes += len(hops)
                else:
                    c.evaluate(full_hops, state)
                    assert state["output"] == direct_heads(k, root, values >> root & 1, diff)
                calls += 1
        ids = list(range(k))
        assert not c.successful((1 << k)-1, 0, 0, ids)
        assert not c.successful((1 << k)-1, 3, 0, ids)
        assert not c.successful((1 << k)-1, 1, 0, [0]*k)
    return calls, prefixes, scan_tests


def larger_cycles():
    rng = Random(91134)
    checks = prefixes = 0
    for k, length in ((10, 4), (34, 8), (80, 16), (130, 16)):
        c = DyadicMarkerCycle(k, length)
        scans = tuple(c.scan())
        hops = [tuple(c.hop(t)) for t in range(1, c.hops+1)]
        for trial in range(4):
            seed = rng.getrandbits(64)
            direct = Random(seed)
            raw = [tuple(direct.randrange(r) == 0 for _ in range(k))
                   for r in (length >> j for j in range(length.bit_length()-1))]
            candidates = c.candidate_mask(Random(seed))
            assert candidates == mask(markers(raw))
            root = rng.randrange(k)
            leaders = 1 << root
            values, diff = rng.getrandbits(k), rng.getrandbits(k)
            ids = list(range(k))
            rng.shuffle(ids)
            state = c.initial(candidates, leaders, values, diff, ids)
            c.evaluate(scans, state)
            distances = check_scan_interface(c, state, candidates, leaders, values, diff, ids)
            assert 0 < min(distances) <= max(distances) <= c.window
            assert (candidates | leaders).bit_count() <= c.hops
            check_hops(c, state, hops, root, values, diff, ids)
            prefixes += len(hops)
            checks += 1
        if c.hops < k:
            assert not c.successful((1 << k)-1, 1, 0, ids)
    return checks, prefixes


def reflected_hop_regression():
    # Exercise the actual reversible scanner independently of the coordinator
    # that assigns it private storage. Only its three named outputs cross
    # this adapter; scanner-private and token-private scratch are disjoint.
    from reflected_ids_on_the_native_cycle import ReflectedIDTransport, _apply

    rng = Random(184784)
    cases = prefixes = 0
    for k, length in ((4, 1), (6, 2), (10, 4), (34, 8), (80, 16)):
        c = DyadicMarkerCycle(k, length)
        reflected = ReflectedIDTransport(c.window, c.identifier, difference="difference")
        scan = tuple(reflected.scan())
        hops = [tuple(c.hop(t)) for t in range(1, c.hops+1)]
        tape = tuple(g for h in hops for g in h)
        if length == 1:
            candidates = [(1 << k)-1]
        elif k == 6:
            candidates = sorted({mask(markers([unpack(raw, k)])) for raw in range(1 << k)})
        else:
            candidates = [c.candidate_mask(rng) for _ in range(4)]
        for marks in candidates:
            diffs = range(1 << k) if k <= 6 else [rng.getrandbits(k) for _ in range(3)]
            for serial, diff in enumerate(diffs):
                root = rng.randrange(k)
                leader, values = 1 << root, rng.getrandbits(k)
                ids = rng.sample(range(1 << len(c.identifier)), k)
                state = c.initial(marks, leader, values, diff, ids)
                work = dict.fromkeys(reflected.names, 0)
                work["mark"] = state["mark"] = leader | marks
                work["difference"] = diff
                work.update((wire, state[wire]) for wire in c.identifier)
                _apply(k, work, scan)
                state["found"] = work[reflected.valid]
                state["segment"] = work[reflected.path_xor]
                for sent, received in zip(reflected.previous_id, c.previous_id):
                    state[received] = work[sent]
                state[c.stamp[0]] = leader
                state["orient"] = leader & values
                distances = check_scan_interface(c, state, marks, leader, values, diff, ids)
                assert min(distances) > 0
                early_clock = unpack_bank(work, reflected.strict_distance, k)
                assert early_clock == tuple(d-1 for d in distances)
                if serial == 0:
                    check_hops(c, state, hops, root, values, diff, ids)
                    prefixes += len(hops)
                else:
                    c.evaluate(tape, state)
                    assert state["output"] == direct_heads(k, root, values >> root & 1, diff)
                cases += 1
    return cases, prefixes


def wrapped_reflected():
    """Run the public reflected scanner, with real register aliases, directly into hop."""
    rng = Random(97219)
    cases = fast = 0
    for k, length in ((4, 1), (6, 2), (10, 4), (18, 8), (80, 16)):
        c = ReflectedDyadicMarkerCycle(k, length)
        assert (c.transport is not None) == (k >= 10)
        scan = tuple(c.scan())
        hops = [tuple(c.hop(t)) for t in range(1, c.hops+1)]
        for _ in range(6):
            candidates = c.candidate_mask(rng)
            root = rng.randrange(k)
            leader, values, diff = 1 << root, rng.getrandbits(k), rng.getrandbits(k)
            ids = rng.sample(range(1 << len(c.identifier)), k)
            state = c.initial(candidates, leader, values, diff, ids)
            c.evaluate(scan, state)
            check_scan_interface(c, state, candidates, leader, values, diff, ids)
            check_hops(c, state, hops, root, values, diff, ids)
            cases += 1
            fast += c.transport is not None
    return cases, fast


def literal_parking_and_shift():
    # Use the prior exact Z[zeta_8] row simulator. It expands every named
    # endpoint row and treats the registered same-clause private SWAP as a
    # basis permutation. These small sizes use the ordinary token fallback.
    from check_broadcasting_marker_orientations_on_the_native_cycle import native_basis, physical_word
    from native_sparse_marker_pulses import marker_cost

    def lift(comp, site, word):
        return sum(((word >> i) & 1) << (v-1) for i, v in enumerate(comp.orbit[site]))

    parks = shifts = layers = 0
    for k, length, samples in ((4, 1, ((),)), (6, 2, ((1,), (17,)))):
        c = ReflectedDyadicMarkerCycle(k, length)
        for decorated in (False, True):
            comp = NativeDyadicTokenCompiler(c, decorated)
            prep = tuple(comp.marker_preparation())
            for raw in samples:
                bits = mask(markers([unpack(m, k) for m in raw])) if raw else (1 << k)-1
                initial = sum(lift(comp, -comp.blocks[role-1][0][1], value)
                              for role, value in zip(c.layout.raw, raw))
                expected = sum(lift(comp, site, value) for site, value in zip(comp.saved_raw, raw))
                expected |= lift(comp, comp.reg["candidate"], bits)
                result, count, rotations = native_basis(comp, prep, initial)
                assert result == expected and rotations == 0
                assert count == marker_cost(k, length)[0] + 9*(1+len(raw))
                parks += 1
                layers += count

            right = tuple(comp.instruction(("shift", "orient")))
            left = tuple(comp.instruction(("shift_left", "orient")))
            assert left == tuple(reversed(right))
            # Use a nonsymmetric word and a dirty bystander; check the other
            # registers, parity phases and every physical output wire exactly.
            source = {"orient": 3, "seed_value": 5}
            expected = dict(source)
            expected["orient"] = 1 | (1 << (k-1))
            result, count, rotations = native_basis(comp, left, physical_word(comp, source))
            assert result == physical_word(comp, expected) and rotations == 0
            roundtrip, _, _ = native_basis(comp, right, result)
            assert roundtrip == physical_word(comp, source)
            shifts += 1
            layers += 2*count
    return parks, shifts, layers


def native_completions():
    rng = Random(9151)
    probabilities = draws = rows = 0
    for k, length in ((4, 1), (6, 2)):
        c = DyadicMarkerCycle(k, length)
        tape = tuple(c.gates())
        candidates = c.candidate_mask(rng)
        root, ids = k-1, list(range(k))
        routed = {}
        for diff in range(1 << k):
            if diff.bit_count() % 2 == 0:
                for value in (0, 1):
                    state = c.initial(candidates, 1 << root, value << root, diff, ids)
                    routed[diff, value] = c.evaluate(tape, state)["output"]
        assert len(set(routed.values())) == 1 << k
        for decorated in (False, True):
            target = AlternatingHeadCycle(k, decorated, F(2, 3))
            law = defaultdict(F)
            for (diff, _), out in routed.items():
                law[out] += target.wall_odds**(k-diff.bit_count())
            total = sum(law.values())
            for heads, weight in law.items():
                assert weight / total == target.head_probability(unpack(heads, k))
                probabilities += 1
            _, last, blocks = print_native(target.clauses, decorated)
            for exact in (False, True):
                word = c.draw(target, rng, exact=exact)
                assert set(word) == set(range(1, last+1))
                assert all(value in (0, 1) for value in word.values())
                native_failures = sum(not any(word[abs(v)] ^ (v < 0) for v in row)
                                      for block in blocks for row in block)
                assert target.probability(word) * target.partition() == target.t**native_failures
                rows += sum(map(len, blocks))
                draws += 1
    return probabilities, draws, rows


def main():
    calls, small_prefixes, scans = small_cycles()
    large, large_prefixes = larger_cycles()
    reflected, prefixes = reflected_hop_regression()
    wrappers, fast = wrapped_reflected()
    parks, shifts, layers = literal_parking_and_shift()
    words, draws, rows = native_completions()
    print(f"{calls} small-cycle marked trajectories, {scans} standalone scan contracts")
    print(f"{large} larger seeded schedules and {small_prefixes+large_prefixes} hop prefixes")
    print(f"{reflected} reflected scan/hop compositions with {prefixes} intermediate hops")
    print(f"{wrappers} public reflected trajectories, {fast} used reflected transport")
    print(f"{parks} literal marker parkings, {shifts} native inverse shifts on both printers, "
          f"{layers} native row layers")
    print(f"{words} exact conditional head probabilities, {draws} native completions, "
          f"{rows} printed rows rescored")


if __name__ == "__main__":
    main()
