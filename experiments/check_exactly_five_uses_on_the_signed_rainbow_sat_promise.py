"""Check the fan-out on arbitrary auxiliary bits and the two full degree-five outputs."""

from collections import Counter
from hashlib import sha256
from itertools import product
from struct import pack
import z3

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import (
    boolean_score, color_score, complete_native,
)
from compiling_cubic_exact_one_to_signed_rainbow_sat import COLORS, regularize_five
from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import compile_five, five_block
from six_occurrences_for_the_signed_rainbow_sat_promise import PORT, decode_port
from compiling_cubic_exact_one_to_signed_rainbow_sat import port_pattern, fits


POSITIVE = tuple(tuple((i+j) % 6 for j in COLORS) for i in range(6))
NEGATIVE = ((0,1,2), (0,1,3), (0,4,5), (1,4,5), (2,3,4), (2,3,5))


def actual_sat(rows):
    n = max(abs(lit) for row in rows for lit in row)
    variables = [None] + [z3.Bool(f"b{i}") for i in range(1,n+1)]
    solver = z3.SolverFor("QF_FD")
    solver.add(*(z3.Or(*(variables[abs(lit)] if lit>0 else z3.Not(variables[-lit])
                        for lit in row)) for row in rows))
    status = solver.check()
    if status == z3.unsat:
        return None
    assert status == z3.sat
    model = solver.model()
    return {i: int(z3.is_true(model.eval(variables[i], model_completion=True))) for i in range(1,n+1)}


def controls():
    edges, rows = five_block()
    assert len(edges) == 462 and len(rows) == len({frozenset(r) for r in rows}) == 564
    assert all(len({abs(lit) for lit in row}) == 3 for row in rows)
    assert all(len({edges[abs(lit)-1][lit < 0][k] for lit in row}) == 3
               for row in rows for k in COLORS)
    counts = Counter(abs(lit) for row in rows for lit in row)
    assert Counter(counts.values()) == {1:34, 2:111, 3:61, 4:27, 5:229}
    assert all(counts[n] == 2 for n in range(109,139))
    # Arbitrary, potentially inconsistent private bits. When a root wins,
    # every satisfying assignment to this local fan-out forces all 12 outputs.
    # Use actual local rows with an actual number of terminals at every vertex.
    graph_edges = edges[:108]
    directions = ((1,1,2), (2,2,1))
    index = {edge: i for i, edge in enumerate(graph_edges,1)}
    signed = index | {(v,u): -i for (u,v),i in index.items()}
    for i,u in enumerate(product(COLORS, repeat=3)):
        v,w = [tuple((a+b)%3 for a,b in zip(u,d)) for d in directions]
        x,y = signed[u,v], signed[u,w]
        clones = range(139 + 12*i, 151 + 12*i)
        generated = [row for row in rows if any(abs(lit) in clones for lit in row)]
        assert all(ab in clones for ab in [abs(generated[0][-1]), abs(generated[1][-1])])
        tasks = [row for row in generated if abs(row[-1]) not in clones]
        assert 6 <= len(tasks) <= 12
        internal = [row for row in generated if abs(row[-1]) in clones]
        for clone_bits in product((0,1), repeat=12):
            assigned = dict(zip(clones, clone_bits))
            assigned.update({abs(x):int(x>0), abs(y):int(y>0)})
            if not boolean_score(internal, assigned):
                assert all(assigned[abs(lit)] == (lit<0) for row in tasks for lit in row[:2])
    # Independent selection test for all possible values of a per-copy port.
    for bits in product((0,1),repeat=5):
        for t,c in product((0,1), COLORS):
            if fits(port_pattern(PORT,t,c),bits):
                assert decode_port(bits) == t


def image_digest(rows):
    digest = sha256()
    for row in rows:
        digest.update(pack(">iii", *row))
    return digest.hexdigest()[:16]


def two_full_images():
    for honest, old in ((True, POSITIVE), (False, NEGATIVE)):
        source_prices = Counter(sum(sum(x[v] for v in row) != 1 for row in old)
                                for x in product((0,1), repeat=6))
        assert min(source_prices) == (0 if honest else 2)
        image = compile_five(old)
        raw = tuple(image.clauses())
        occurrences = Counter(abs(lit) for row in raw for lit in row)
        assert Counter(occurrences.values()) == {1:204,2:486,3:366,4:252,5:1374}
        assert (len(raw),len(occurrences)) == (3384,2682)
        arbitrary = actual_sat(raw)
        assert (arbitrary is not None) == honest
        if honest:
            assert boolean_score(raw, arbitrary) == 0
            read = image.decode(arbitrary)
            assert all(sum(read[v] for v in row) == 1 for row in old)
            sources = [dict(enumerate(x)) for x in product((0,1), repeat=6)
                       if all(sum(x[v] for v in r)==1 for r in old)]
            assert len(sources) == 3
            for source in sources:
                candidate = image.honest_arcs(source)
                assert color_score(raw, candidate) == 0
            arcs = image.honest_arcs(sources[0])
        else:
            # Locally select slot zero, then keep the first signed color pair
            # at each shared comparison. This gives an explicit near-pass.
            edges, _ = five_block()
            arcs = {}
            for names in image.names:
                for n,(u,v) in zip(names, edges, strict=True):
                    arcs.setdefault(n,(u[0],v[0]))
        raw_color_loss = color_score(raw, arcs)
        assert (raw_color_loss == 0) == honest
        reg, copies = regularize_five(raw)
        paid = Counter(abs(lit) for row in reg for lit in row)
        assert (len(paid),len(reg)) == (40230,67050) and set(paid.values()) == {5}
        assert len({frozenset(r) for r in reg}) == len(reg)
        assert all(len(set(map(abs,r))) == 3 for r in reg)
        rotated = {n: tuple((a+s)%3 for a in arcs[v]) for (v,s,_),n in copies.items()}
        assert color_score(reg, rotated) == 15*raw_color_loss
        word = {v:int(a<b) for v,(a,b) in rotated.items()}
        price = boolean_score(reg, word)
        assert (price == 0) == honest
        assert (price >= 30 or honest) and price < len(reg)/16
        for s,i in product(COLORS,range(5)):
            sub = {v:word[copies[v,s,i]] for v in occurrences}
            decoded = image.decode(sub)
            assert sum(sum(decoded[v] for v in row) != 1 for row in old) <= boolean_score(raw,sub)
        native = tuple(complete_native(reg,word,decorated) for decorated in (False,True))
        assert all(x[2] == price for x in native)
        print("honest",honest,"source optimum",min(source_prices),"raw",image_digest(raw),
              "regular",image_digest(reg),"unrotated color errors",raw_color_loss,
              "weak",price,"native",native,flush=True)


if __name__ == "__main__":
    controls()
    print("checked 110592 actual private-bit trials and 1692 signed rainbow rows",flush=True)
    two_full_images()
