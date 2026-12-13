"""Original prints, hostile comparison order, signed-parse checks and exact lift bills."""

from hashlib import sha256
from random import Random
from sys import argv

import numpy as np

from canceling_unobserved_star_components_in_activity_polynomials import indices
from check_receiving_colored_prism_joins_from_numbered_measurements import controls, latin
from check_three_positive_uses_at_two_unobserved_sat_names import folded
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from linear_positive_triples_on_a_programmable_prism import LinearMarker
from packed_numbered_prism_three_cycle_inputs import PackedReader, emit, repair
from receiving_colored_prism_joins_from_numbered_measurements import BundlePairs, ReceivedJoin
from shared_color_completions_at_the_prism_marker import SharedColorTable


def raw(seed, decorated, programs, expected):
    digest = None
    for case, (program, counts) in enumerate(zip(programs, expected, strict=True)):
        data, pins, pairs, tap = emit(program, decorated, seed)
        fingerprint = sha256(memoryview(data)).hexdigest()
        if digest is None:
            digest, frame, query = fingerprint, pins, tap
            seen = set(pairs)
            reader = PackedReader(data)
            print("signed", decorated, len(data), digest, len(pins), tap, flush=True)
        else:
            assert np.array_equal(reader.native.printed, data)
            assert (digest, frame, query) == (fingerprint, pins, tap)
            assert len(seen-set(pairs)) == 120
        assert len({v for edge, _ in pairs for v in edge}) == 2*len(pairs)
        del data
        model = ReceivedJoin(reader, pins, pairs, tap)
        assert model.program == program
        table = SharedColorTable(model.triples, model.marker)
        assert table.counts() == counts
        if program.m == 12:
            assert SharedColorTable(model.triples, model.marker, projected=True).counts() == (6,8)
        lo, hi = model.interval(counts)
        assert lo*sum(counts) <= counts[1] <= hi*sum(counts)
        assert (hi-lo)*(1 << (13*reader.n)) < 1
        print("ground", case, reader.n, len(pairs), counts, model.unit,
              model.fiber.lift_count.bit_length()-1, flush=True)
        repeat = 2*reader.n+31
        pivots = 3*reader.n + (7*reader.n//2)*repeat
        assert model.law.floor == -8*model.law.n
        rng = Random(71+case)
        bills = []
        # These conditioned samples check the two nonempty cells separately.
        for bit, count in enumerate(counts):
            if count:
                named = model.lift(table.draw(rng,bit=bit), rng)
                bills.append((bit,named))
        # One unconditioned draw makes the thermal race explicit.
        bills.append((None, model.draw(counts, table.draw, rng)))
        for bit, named in bills:
            cost, bits = reader.native.complete(named)
            actual = int(bits[tap[0]] ^ bits[tap[1]])
            assert all(bits[x] == b for x, b in pins.items())
            assert all(bits[x]^bits[y] == z for (x,y),z in pairs)
            assert bit is None or actual == bit
            base, registered = reader.native.prices(bits, repeat)
            assert base == cost
            fixed_cost, fixed = reader.native.complete(repair(reader,model,named))
            assert all(fixed[x] == b for x,b in pins.items())
            assert all(fixed[x]^fixed[y] == z for (x,y),z in pairs)
            assert all(fixed[t] == bits[t] for t in tap)
            unit, final = reader.native.prices(fixed, repeat)
            assert unit == fixed_cost
            assert final <= 45*reader.n+75*(1+len(model.fiber.logical))*repeat
            assert 16*final < 45*pivots
            print("complete", case, bit, actual, len(bits)-1, cost, registered,
                  "repaired",fixed_cost,final,"threshold",45*pivots,"/16",flush=True)


def signs():
    program = LinearMarker(folded(0),folded=True).program
    for layout in (False,True):
        data,pins,measured,tap = emit(program,layout,5112)
        small = PackedReader(data)
        # The sign on a private helper of degree one can always change.
        helper = abs(int(small.native.private[0,2]))
        idx = np.flatnonzero(np.abs(data.ravel()) == helper)
        assert len(idx) == 1
        data.ravel()[idx[0]] *= -1
        other = PackedReader(data)
        assert np.array_equal(other.native.source,small.native.source)
        # One occurrence of the shared anchor cannot be switched in isolation.
        k = np.flatnonzero(np.abs(data.ravel()) == small.native.anchor)[0]
        data.ravel()[k] *= -1
        try:
            PackedReader(data)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a single damaged anchor sign")
        print("helper gauge valid and isolated anchor switch invalid",layout,flush=True)


def legacy(decorated):
    program = LinearMarker(folded(0), folded=True).program
    data, pins, measured, tap = emit(program, decorated, 8211+decorated)
    small = PackedReader(data)
    ref = small.condition(small.read_pins(pins))
    fiber = BundlePairs(small.native,ref,measured,tap)
    # Reparse the identical rows through the old unspecialized path.
    regular = NumberedCyclicSAT(tuple(map(int, row)) for row in data)
    other = regular.condition(regular.read_pins(pins),ref.spins.q)
    assert tuple(small.native.sites) == tuple(regular.native.sites)
    assert other.fixed_word == ref.fixed_word
    assert ref.spins.floor == other.spins.floor
    assert ref.nodes != () and len(ref.nodes) == len(other.nodes)
    assert {tuple(sorted(s)): ref.gauge[v] for v in ref.nodes for s in (ref.bundle_sites[v],)} == {
        tuple(indices(other.bundles[v])):other.gauge[v] for v in other.nodes}
    rng = Random(786)
    named = fiber.lift(fiber.uniform_logical(rng),rng)
    a, u = small.native.complete(named)
    b, v = regular.native.complete(named)
    assert a == b and len(v) == len(u)-1
    # Some private pad signs and pivot ties can differ. Check all observed names.
    assert all(u[x] == v[x] for x in small.native.sites)
    print("independent legacy parse", decorated, len(data), len(v), a, flush=True)


if __name__ == "__main__":
    if len(argv)==3 and argv[1]=="legacy":
        legacy(bool(int(argv[2])))
    else:
        signs()
        for layout in (False,True):
            raw(8211+layout,layout,controls(),((1,2),(1,0)))
            raw(5111+layout,layout,[latin(2)],[(4,1)])
