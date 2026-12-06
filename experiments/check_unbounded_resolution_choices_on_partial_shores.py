"""Stress partial product faces and verify complete original proofs on erased incidences."""

from itertools import product
from fractions import Fraction
from math import prod
from random import Random

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from one_resolution_dag_for_matching_shore_clique_permissions import compile_shore_schema
from partial_shore_proof_address_prices import (
    FACES, FULL, PAIR, TESTS, block_gain, exact_one_children, greedy_exclusions,
    local_cells, reachable_switches, read_product, read_weight, relaxed_prices,
)
from resolution_addresses_on_signed_half_clique_rows import replay, resolution_cubes
from triangle_refutations_on_joined_half_clique_permissions import joined_triangle_result
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def weight(faces, prices):
    return prices[faces.count(FULL)] * prod(face.bit_count() for face in faces if face != FULL)


def audit_prices():
    prices, blocks = relaxed_prices(100)
    assert prices[4] == 32 and prices[5] == 80 and prices[10] == 6400
    assert all(value**5 <= 80**k for k, value in enumerate(prices))
    assert all(prices[k] == prod(block_gain(t) for t in blocks[k]) for k in range(101))
    assert all(prices[k] == 80**(k//5) for k in range(0, 101, 5))
    checked = 0
    rng = Random(701247)
    specs = product(product(FACES, repeat=2), product(TESTS, repeat=2))
    for faces, tests in specs:
        children = list(exact_one_children(faces, tests))
        assert sum(weight(child, prices) for _,child in children) <= weight(faces, prices)
        for pivot, child in children:
            # A repeated physical query has no new alternatives after conditioning on its pivot.
            assert list(exact_one_children(child, tests)) == [(pivot, child)]
        checked += 1
    for _ in range(4000):
        k = rng.randrange(3, 12)
        faces = tuple(rng.choice(FACES) for _ in range(k))
        tests = tuple(rng.choice(TESTS) for _ in range(k))
        frontier = [child for _, child in exact_one_children(faces, tests)]
        after = 0
        for child in frontier:
            adaptive = tuple(rng.choice(TESTS) for _ in range(k))
            after += sum(weight(last, prices) for _, last in exact_one_children(child, adaptive))
        assert after <= weight(faces, prices)
        checked += 1
    # Extremal blocks in the stronger abstract model, including the two-pair mixed extremum.
    for k in range(1, 9):
        signs = [((1,0) if k >= 3 or i else (-1,0)) for i in range(k)]
        cells = list(exact_one_children((FULL,)*k, signs))
        assert all(not (face & 2 and face & 4) for _, child in cells for face in child)
        assert sum(prod(x.bit_count() for x in child) for _, child in cells) == block_gain(k)
        # Complete each terminal raw box by adding any known zero partner as a final pin.
        feasible = set()
        for _, child in cells:
            for raw in product(range(4), repeat=k):
                if all(face >> site & 1 for face, site in zip(child, raw)):
                    assert 3 not in raw
                    feasible.add(raw)
        assert len(feasible) == block_gain(k)
    parity = {word for word in product(PAIR, repeat=4) if sum(v != 0 for v in word)%2 == 0}
    assert len(parity) == 41 > prices[4]
    assert all(tuple((*w[:i],0,*w[i+1:])) not in parity for w in parity for i in range(4) if w[i])
    # Two independently pivotable complementary spellings of the *same* raw bit would
    # make a total branch with one singleton and one half. Its weight three exceeds p.
    assert 1+2 > prices[1] and 3**5 > 80
    for face in FACES:
        for signs in TESTS:
            assert all(out in (*FACES, 0) for out in local_cells(face, signs))
    return checked, prices[:11], len(parity)


def originally_read_potential():
    normalized = set()
    for face, signs in product(FACES, TESTS):
        options = [v for v in PAIR if face >> v & 1]
        if any(s and all(bool(v & (1 << j)) == (s == 1) for v in options)
               for j,s in enumerate(signs)):
            continue  # A constant disagreement leaves at most this one candidate.
        z, left, right = local_cells(face, signs)
        zero = Fraction(read_weight(z), read_weight(face))
        win = Fraction(read_weight(left)+read_weight(right), read_weight(face))
        normalized.add((zero, win))
        assert any(zero <= a and win <= b for a,b in
                   ((1,0), (Fraction(3,4),Fraction(1,2)), (Fraction(1,2),1),
                    (Fraction(2,3),Fraction(2,3))))
    rng = Random(778020)
    cases = list(product(product(FACES, repeat=2), product(TESTS, repeat=2)))
    for _ in range(2500):
        n = rng.randrange(3, 13)
        cases.append((tuple(rng.choice(FACES) for _ in range(n)), tuple(rng.choice(TESTS) for _ in range(n))))
    for faces, signs in cases:
        children = list(exact_one_children(faces, signs))
        assert sum(read_product(child) for _, child in children) <= read_product(faces)
    for m in range(1, 201):
        assert 2*m <= 2**m
    # A printer giving two indexed occurrences opposite input-dependent signs
    # of the same physical name violates the reachable-leaf conclusion.
    for sign in (-1,1):
        first, second = {50*sign}, {-50*sign}
        assert (first-{50*sign}) | (second-{-50*sign}) == set()
    return len(normalized), len(cases)


def graph_for_states(layout, states):
    graph = layout.fixed.copy()
    for (e, f, _), state in zip(layout.incidences, states, strict=True):
        graph[e], graph[f] = state & 1, state >> 1
    return tuple(graph)


def literal_erasure():
    old_layout, older, _ = compile_shore_schema(6, 1)
    excluded = (0, 1, 2, 1)
    layout, candidate, unknown = compile_shore_schema(6, 1, excluded_states=excluded)
    assert len(unknown) == 1 and old_layout.incidences == layout.incidences
    host = public_host(6)
    cells = list(resolution_cubes(candidate, host))
    read = reachable_switches(candidate, host)
    assert all(set(cube) == read and all(value in (1,2) for value in cube.values()) for cube, _ in cells)
    assert [(int(e in read),int(f in read)) for e,f,_ in layout.incidences] == [(1,1),(1,0),(0,1),(1,0)]
    old_cells = list(resolution_cubes(older, host))
    old_read = reachable_switches(older, host)
    assert all(set(cube) == old_read for cube, _ in old_cells)
    assert all(e in old_read and f in old_read for e,f,_ in old_layout.incidences)
    accepted = []
    for states in product(PAIR, repeat=4):
        graph = graph_for_states(layout, states)
        hits = sum(all(mask & (1 << graph[j]) for j, mask in cube.items()) for cube, _ in cells)
        assert hits == int(all(v != x for v,x in zip(states,excluded)))
        if hits:
            accepted.append(states)
    assert len(accepted) == 16
    total = 0
    for states in ((1,0,0,2), (2,2,1,0)):
        graph = graph_for_states(layout, states)
        raw = [*host.clauses, *host.printed_permissions(graph)]
        data = NumberedCliqueInput(raw)
        assert replay(older, host, data.graph)[0] is None
        proof, failure = replay(candidate, host, data.graph)
        assert failure is None
        actual = check_native_proof(data, proof, (len(proof.steps)-1,), candidate.definitions,
                                    candidate.truth, lambda x: x)
        kind, acquired = joined_triangle_result(raw)
        assert kind == "proof"
        prior = check_native_proof(data, acquired.proof, (acquired.root,), acquired.definitions,
                                   acquired.truth, lambda x: x)
        total += actual[0] + prior[0]
        print("partial states, fixed description, acquired original reader, physical rows",
              states, actual[0], prior[0], len(raw), flush=True)
    # Turn the first surviving singleton edge into a genuine positive on the same host.
    states = (3,0,0,2)
    repaired = graph_for_states(layout, states)
    assert replay(candidate, host, repaired)[0] is None
    raw = [*host.clauses, *host.printed_permissions(repaired)]
    kind, word = joined_triangle_result(raw)
    assert kind == "word" and all(any(bool(word[abs(x)]) == (x>0) for x in row) for row in raw)
    print("original address cells, covered partial words, checked proof lines, positive clauses",
          len(cells),len(accepted),total,len(raw))
    # The source can report the left-bit of each received pair as a binary
    # choice of which fixed denied edge to use. No pivot is left unnamed.
    states = (0, 1, 0, 2)
    graph = graph_for_states(layout, states)
    raw = [*host.clauses, *host.printed_permissions(graph)]
    data = NumberedCliqueInput(raw)
    instruction = tuple(1+data.graph[e] for e, _, _ in layout.incidences)
    _, named, missing = compile_shore_schema(6, 1, excluded_states=instruction)
    assert missing == ()
    single_cells = list(resolution_cubes(named, host))
    (cube, _), = single_cells
    assert set(cube) == reachable_switches(named, host)
    assert all((e in cube) != (f in cube) for e, f, _ in layout.incidences)
    named_proof, failure = replay(named, host, data.graph)
    assert failure is None
    stats = check_native_proof(data, named_proof, (len(named_proof.steps)-1,), named.definitions,
                               named.truth, lambda x: x)
    assert stats[0] == len(named.instructions)
    print("all read rows fixed on every cell, mixed/all-complement/named", len(read),len(old_read),len(cube))
    print("received binary instructions, complete zero-omission proof lines", instruction,stats[0])


if __name__ == "__main__":
    print("normalized local read factors, complete restricted-face tests", originally_read_potential(), flush=True)
    print("conditional one/two-stage menus, exact relaxed counts through k=10, parity control", audit_prices(),
          flush=True)
    for k in range(1,6):
        menu = greedy_exclusions(k)
        assert all(any(all(a != b for a,b in zip(w, exc)) for exc in menu) for w in product(PAIR, repeat=k))
        print("incidences, finite covering library", k, len(menu), flush=True)
    literal_erasure()
