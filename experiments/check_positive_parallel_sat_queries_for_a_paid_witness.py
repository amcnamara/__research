"""Check every decision and fair-tape output on the full three-name permission cube."""

from collections import Counter
from functools import lru_cache
from random import Random

import z3

from positive_parallel_sat_queries_for_a_paid_witness import BucketQuery, ParallelSATWitness, random_permutation
from sat_witness_inversions_on_permissions_and_binary_addresses import clause_catalogue, row_holds


@lru_cache(maxsize=None)
def catalogue(names):
    return tuple(clause_catalogue(names))


def approved(n, raw):
    return [x for x in range(1 << n) if all(raw >> i & 1 or row_holds(c,x)
                                          for i,c in enumerate(catalogue(n)))]


def in_prefix(word, equations):
    return all((word & a).bit_count()%2 == b for a,b in equations)


def expression(row, bits):
    return z3.Or(*[bits[v] if v > 0 else z3.Not(bits[-v]) for v in row])


def projected_answers(query, sets, rng):
    """Solve every raw setting with incremental activation of its copied required clauses."""
    bits = [None, *[z3.Bool(f"x{i}") for i in range(1, query.names+1)]]
    enables = [z3.Bool(f"required{i}") for i in range(len(catalogue(query.n)))]
    solver = z3.Solver()
    solver.add(*(expression(row,bits) for row in query.fixed))
    for source,row in query.copied:
        solver.add(z3.Implies(enables[source], expression(row,bits)))

    # Also construct and parse a whole actual permission vector without activation symbols.
    sample = rng.randrange(len(sets))
    raw = query.permissions(sample)
    received = [row for take,row in zip(raw,catalogue(query.names),strict=True) if not take]
    direct = z3.Solver()
    direct.add(*(expression(row,bits) for row in received))
    direct_answer = direct.check() == z3.sat

    table = 0
    for source_mask,words in enumerate(sets):
        live = [x for x in words if in_prefix(x,query.equations)]
        if query.kind == -1:
            expected = len(live) >= 2
        elif query.kind == 0:
            expected = bool(live)
        else:
            expected = any(x >> (query.kind-1) & 1 for x in live)
        assumptions = [gate for i,gate in enumerate(enables) if not source_mask >> i & 1]
        answer = solver.check(*assumptions) == z3.sat
        assert answer == expected
        if source_mask == sample:
            assert direct_answer == answer
        table |= int(answer) << source_mask
    return table, len(raw), len(received)


def whole_reader():
    n = 3
    pilots = [tuple((1 << i, (v >> i) & 1) for i in range(n)) for v in range(8)]
    library_rng = Random(7)
    tapes = [[random_permutation(n,library_rng) for _ in range(6)] for _ in range(16)]
    reader = ParallelSATWitness(n,pilots,tapes)
    rng = Random(32928)
    old_inputs = 1 << len(catalogue(n))
    sets = [approved(n,raw) for raw in range(old_inputs)]
    witness_sets = {tuple(words) for words in sets}
    assert len(witness_sets) == 256
    answers = []
    physical_coordinates = physical_required = 0
    for query in reader.queries:
        table,width,rows = projected_answers(query,sets,rng)
        answers.append(table)
        physical_coordinates += width
        physical_required += rows

    def repeated(table):
        return sum(table << (t*old_inputs) for t in range(len(tapes)))

    unit = (1 << old_inputs)-1
    universe = repeated(unit)
    responses = [repeated(t) for t in answers]
    responses += [sum(unit << (t*old_inputs) for t in range(len(tapes)) if t >> i & 1)
                  for i in range(reader.tape_bits)]
    values = reader.circuit.evaluate(responses, universe)
    successes = Counter()
    depths = Counter()
    zero_success = abstentions = 0
    for raw,words in enumerate(sets):
        for tape,hashes in enumerate(tapes):
            index = tape*old_inputs+raw
            actual = tuple((values[wire] >> index) & 1 for wire in reader.outputs)
            j = max([0, *[i for i in range(1,n+1)
                           if 24*sum(any(in_prefix(w,h[:i]) for w in words) for h in pilots)
                              >= 7*len(pilots)]])
            assert all((values[wire] >> index) & 1 == (j >= i)
                       for i,wire in enumerate(reader.levels))
            depth = min(n,j+1)
            depths[depth] += 1
            groups = [[x for x in words if in_prefix(x,h[:depth])] for h in hashes]
            word = next((group[0] for group in groups if len(group)==1), None)
            flag, *bits = actual
            literal_word = sum(b << i for i,b in enumerate(bits))
            assert flag == (word is not None) and literal_word == (word or 0)
            if flag:
                assert all(raw >> i & 1 or row_holds(row,literal_word)
                           for i,row in enumerate(catalogue(n)))
                successes[raw] += 1
                zero_success += int(literal_word == 0)
            else:
                abstentions += 1
    minimum = min(successes[raw] for raw,words in enumerate(sets) if words)
    assert minimum == 11 and zero_success and abstentions
    kinds = Counter((table,len(parents)) for table,parents in reader.circuit.gates)
    assert kinds.keys() <= {(0,0),(1,0),(1,1),(8,2),(14,2)}
    assert kinds[1,1] == 7
    return dict(queries=len(reader.queries), decisions=old_inputs*len(reader.queries),
                full_query_positions=physical_coordinates, independently_read_rows=physical_required,
                gates=len(reader.circuit.gates), NOTs=kinds[1,1], fair_bits=reader.tape_bits,
                outputs=old_inputs*len(tapes), min_success=(minimum,len(tapes)),
                passed_zero=zero_success, abstentions=abstentions, depth_counts=sorted(depths.items()))


def longer_clauses():
    """Distinguish old-word inequality from helper inequality, and test longer disjunctions."""
    for n in (4,5,7):
        query = BucketQuery(n, [(3,1), (0,0)], -1)
        bits = [None, *[z3.Bool(f"z{i}") for i in range(1,query.names+1)]]
        s = z3.Solver()
        s.add(*(expression(row,bits) for row in query.fixed))
        rng = Random(782+n)
        for i in range(80):
            x = rng.randrange(1 << n)
            y = x if i % 4 == 0 else x ^ (1 << ((i//4)%n)) if i % 4 == 1 else rng.randrange(1 << n)
            xy = x | (y << n)
            assumptions = [v if xy >> j & 1 else z3.Not(v) for j,v in enumerate(bits[1:2*n+1])]
            assert (s.check(*assumptions) == z3.sat) == (x != y and in_prefix(x,query.equations)
                                                         and in_prefix(y,query.equations))
        wrong = BucketQuery(n, [(0,1)], 0)
        assert any(set(row) == {wrong.n+1,wrong.n+2,wrong.n+3} for row in wrong.fixed)
    # OR of independently positive named-bit answers can splice two real words into an illegal one.
    sets = [approved(3,raw) for raw in range(256)]
    raw = sets.index([1,2])
    assert 3 not in sets[raw] and all(any(x >> i & 1 for x in sets[raw]) for i in (0,1))
    return 240, raw


if __name__ == "__main__":
    print("full SAT queries, paid gates and named outputs", whole_reader())
    print("longer two-copy checks and non-singleton splicing control", longer_clauses())
