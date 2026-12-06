"""Stress partial product faces and verify complete original proofs on erased incidences."""

from itertools import product
from math import prod
from random import Random

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from one_resolution_dag_for_matching_shore_clique_permissions import compile_shore_schema
from partial_shore_proof_address_prices import (
    FACES, FULL, PAIR, TESTS, block_gain, exact_one_children, greedy_exclusions,
    local_cells, relaxed_prices,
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


if __name__ == "__main__":
    print("conditional one/two-stage menus, exact relaxed counts through k=10, parity control", audit_prices(),
          flush=True)
    for k in range(1,6):
        menu = greedy_exclusions(k)
        assert all(any(all(a != b for a,b in zip(w, exc)) for exc in menu) for w in product(PAIR, repeat=k))
        print("incidences, finite covering library", k, len(menu), flush=True)
    literal_erasure()
