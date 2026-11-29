"""Falsification controls for tuple restrictions, witness truncation and linear ranks."""

import shutil
import subprocess
import tempfile
from itertools import chain, combinations, permutations, product
from random import Random

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from check_signed_span_programs_on_fixed_graph_permissions import has_clique
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from negative_span_witnesses_on_local_tuple_permissions import (
    TuplePermissions, owner_branch, path_program, truncated,
)
from odd_charge_apex_certificates import field_rank
from signed_span_programs_on_fixed_graph_permissions import in_span


def table_controls():
    rng = Random(3033)
    graphs = truth = relabelled = sides = empty = 0
    for q in (2,3):
        tables = TuplePermissions(((0,),(0,1),(1,)),q)
        forbidden = ((0,),(1,0),(1,))
        length = len(tables.entries)
        assignments = list(tables.assignments())
        singleton = [tables.singletons(a) for a in assignments]
        # Independent binary-side derivation of live canonical rectangles.
        live = set()
        for x,y in product(assignments,repeat=2):
            z = {v:int(x[v] == y[v] and x[v] < q-1) for v in tables.variables}
            failures = [g for g,s in enumerate(tables.scopes) if tuple(z[v] for v in s) == forbidden[g]]
            assert failures
            for g in failures:
                live.add(tables.index[g,tuple(x[v] for v in tables.scopes[g])])
        missing = sum(1 << i for i in range(length) if i not in live)
        empty += missing.bit_count()
        for a in assignments:
            positive = tables.singletons(a)
            negative = tables.negative_lifted_table(a,forbidden)
            assert negative & missing == missing
            assert any(w & ~(positive | missing) == 0 for w in singleton)
            assert not any(w & ~negative == 0 for w in singleton)
            sides += 2
        vectors = set(singleton)
        orbit = {tables.relabel(singleton[0],dict(zip(tables.variables,perms)))
                 for perms in product(permutations(range(q)),repeat=len(tables.variables))}
        assert orbit == vectors
        for word in range(1 << length):
            feasible = any(w & ~word == 0 for w in singleton)
            if word % 53 == 0:
                perms = {v:rng.sample(range(q),q) for v in tables.variables}
                shifted = tables.relabel(word,perms)
                assert any(w & ~shifted == 0 for w in singleton) == feasible
                relabelled += 1
            truth += 1
        for anchors in (1,3,length):
            n = 2*(length+len(tables.scopes))
            ports = [(i,length+i%anchors) for i in range(length)]
            compiled = tables.projection(n,ports)
            trials = range(1 << length) if q == 2 else [*singleton,*(rng.randrange(1 << length) for _ in range(256))]
            for word in trials:
                assert has_clique(compiled.graph(word),n//2) == any(w & ~word == 0 for w in singleton)
                graphs += 1
    return truth,graphs,relabelled,sides,empty


def witness_cost(program,word,prime):
    target,rows = program
    base = [v for label,v in rows if label is None or (label[1] == 1 and word >> label[0] & 1)]
    negative = {}
    for label,v in rows:
        if label is not None and label[1] == 0 and not (word >> label[0] & 1):
            negative.setdefault(label[0],[]).append(v)
    for k in range(len(negative)+1):
        for owners in combinations(negative,k):
            enabled = [*base,*(v for i in owners for v in negative[i])]
            if field_rank(enabled,prime) == field_rank([*enabled,target],prime):
                return k
    return None


def compiler_checks():
    rng = Random(3033)
    packed = upward = nonmonotone = thresholds = reverse = 0
    for prime in (2,3,5):
        for trial in range(20):
            n = 3
            labels = [None,*product(range(n),range(2))]
            rows = [(rng.choice(labels),[rng.randrange(prime) for _ in range(3)]) for _ in range(8)]
            program = ([1,0,0],rows)
            costs = [witness_cost(program,x,prime) for x in range(1 << n)]
            base = [v for a,v in rows if a is None]
            rank = field_rank([*base,*(v for a,v in rows if a is not None and a[1] == 0)],prime)-field_rank(base,prime)
            assert all(c is None or c <= rank for c in costs)
            for budget in range(n+1):
                combined = truncated(program,budget)
                assert all(a is None or a[1] for a,_ in combined[1])
                for x in range(1 << n):
                    expected = any(y & ~x == 0 and c is not None and c <= budget for y,c in enumerate(costs))
                    assert in_span(combined,x,prime) == expected
                    packed += 1
                    if budget == rank:
                        assert expected == any(y & ~x == 0 and c is not None for y,c in enumerate(costs))
                        upward += 1
                        nonmonotone += expected and costs[x] is None
            for x in range(1 << n):
                assert in_span(program,x,prime) == (costs[x] is not None)
    # On this equivalent signed program, each accepting exact-word path is private.
    tables = TuplePermissions(((0,),(0,)),2)
    minima = [tables.singletons(a) for a in tables.assignments()]
    accepted = [x for x in range(16) if any(w & ~x == 0 for w in minima)]
    addressed = path_program(tuple((i,x >> i & 1) for i in range(4)) for x in accepted)
    positive = path_program(tuple((i,1) for i in range(4) if w >> i & 1) for w in minima)
    for prime in (2,3,5):
        for x in range(16):
            cost = witness_cost(addressed,x,prime)
            assert cost == (4-x.bit_count() if x in accepted else None)
            assert witness_cost(positive,x,prime) == (0 if x in accepted else None)
            reverse += 1
        for limit in range(5):
            for x in minima:
                passed = any(in_span(owner_branch(addressed,set(t)),x,prime)
                             for j in range(limit+1) for t in combinations(range(4),j))
                assert passed == (limit >= 2)
                thresholds += 1
    assert nonmonotone
    return packed,upward,nonmonotone,thresholds,reverse


def orbit_cover_controls():
    tables = TuplePermissions(((0,),(0,)),2)
    transversals = [tables.singletons(a) for a in tables.assignments()]
    words = [x for x in range(16) if any(w & ~x == 0 for w in transversals)]
    exact_paths = [tuple((i,x >> i & 1) for i in range(4)) for x in words]
    joined = ranks = 0
    for menu in range(4):
        quick = [w for i,w in enumerate(transversals) if menu >> i & 1]
        solver = path_program(exact_paths+[tuple((i,1) for i in range(4) if w >> i & 1)
                                           for w in quick])
        for prime in (2,3,5):
            assert [w for w in transversals if witness_cost(solver,w,prime) == 0] == quick
            no_negatives = truncated(solver,0)
            for x in range(16):
                gates = [in_span(no_negatives,tables.relabel(x,{0:p}),prime)
                         for p in permutations(range(2))]
                # The fully enabled word has an exact-word path using no disabled row.
                assert any(gates) == (x == 15 or bool(quick and x in words))
                joined += 1
            ranks += len(transversals)
    # Independent two-coordinate group action on 3-by-3 assignment names.
    pairs = tuple(product(range(3),repeat=2))
    actions = [[pairs.index((p[i],q[j])) for i,j in pairs]
               for p,q in product(permutations(range(3)),repeat=2)]
    checks = 0
    for good in range(1,1 << len(pairs)):
        cover = 0
        counts = [0]*len(pairs)
        for action in actions:
            for i,j in enumerate(action):
                if good >> i & 1:
                    counts[j] += 1
                    cover |= 1 << j
        assert cover == (1 << len(pairs))-1
        assert all(c*len(pairs) == len(actions)*good.bit_count() for c in counts)
        checks += len(pairs)
    return ranks,joined,checks


def erasure_and_rank_controls():
    rng = Random(3033)
    n,k = 6,3
    edges = tuple(combinations(range(n),2))
    cliques = [sum(1 << i for i,(a,b) in enumerate(edges) if a in c and b in c)
               for c in combinations(range(n),k)]
    strips = directions = 0
    for _ in range(130):
        subset = rng.randrange(1 << len(edges))
        vertices = sorted({v for i,e in enumerate(edges) if subset >> i & 1 for v in e})
        patterns = {sum(1 << i for i,(a,b) in enumerate(edges)
                        if subset >> i & 1 and a in s and b in s)
                    for size in range(len(vertices)+1) for s in combinations(vertices,size)}
        for _ in range(12):
            x = rng.randrange(1 << len(edges))
            recovered = any(t & ~x == 0 and any(w & ~((x & ~subset)|t) == 0 for w in cliques)
                            for t in patterns)
            assert recovered == any(w & ~x == 0 for w in cliques)
            strips += 1
    for n in range(2,6):
        edges = tuple(combinations(range(n),2))
        for mask in range(1 << len(edges)):
            chosen = [e for i,e in enumerate(edges) if mask >> i & 1]
            owners = {v for e in chosen for v in e}
            groups = [{v} for v in owners]
            for a,b in chosen:
                left = next(g for g in groups if a in g)
                right = next(g for g in groups if b in g)
                if left != right:
                    groups.remove(right)
                    left.update(right)
            rows = [[int(i==a)-int(i==b) for i in range(n)] for a,b in chosen]
            for prime in (2,3,5,7):
                rank = field_rank(rows,prime)
                assert rank == len(owners)-len(groups) and 2*rank >= len(owners)
                directions += 1
    return strips,directions


def native_controls():
    executable = shutil.which("z3")
    if not executable:
        raise RuntimeError("z3 required for independent native decisions")
    tables = TuplePermissions(((0,),(0,)),2)
    n = 6
    ports = ((0,5),(2,5),(4,5),(1,5))
    proj = tables.projection(n,ports)
    host = PermissionHost(n,n//2)
    yes = no = total = model_rows = local_rows = 0
    for a in tables.assignments():
        pos = tables.singletons(a)
        neg = tables.negative_lifted_table(a,((0,),(1,)))
        for word,wanted in ((pos,True),(neg,False)):
            adj = proj.graph(word)
            graph = [adj[u-1] >> (v-1) & 1 for u,v in host.network.edges]
            assert has_clique(adj,n//2) == wanted
            pins = list(host.printed_permissions(graph))
            sites = len(host.fields)+3*len(graph)
            rows = len(host.clauses)+len(pins)
            with tempfile.NamedTemporaryFile(mode="w",suffix=".cnf") as stream:
                stream.write(f"p cnf {sites} {rows}\n")
                stream.writelines(f"{u} {v} {w} 0\n" for u,v,w in chain(host.clauses,pins))
                stream.flush()
                result = subprocess.run([executable,"-dimacs",stream.name],check=True,
                                        capture_output=True,text=True).stdout.splitlines()
            assert result[0] == ("s SATISFIABLE" if wanted else "s UNSATISFIABLE")
            if wanted:
                bits = bytearray(sites+1)
                literals = [int(s) for line in result[1:] if line.startswith("v ") for s in line[2:].split()]
                assert {abs(v) for v in literals if v} == set(range(1,sites+1))
                for v in literals:
                    if v:
                        bits[abs(v)] = int(v>0)
                assert old_loss(chain(host.clauses,pins),bits) == 0
                chosen = proj.witness((a[0],a[0]))
                local = host.lift({v+1 for v in chosen})
                local.extend([0]*(3*len(graph)))
                assert old_loss(chain(host.clauses,pins),local) == 0
                yes += 1
                model_rows += rows
                local_rows += rows
            else:
                no += 1
            total += rows
    return yes,no,total,model_rows,local_rows


if __name__ == "__main__":
    print("table inputs, raw graph decisions, relabelled words, lifted sides, empty rectangles",
          table_controls(),flush=True)
    print("matrix truncations, rank-budget closures, new accepted words, sharp endpoints, exact witness costs",
          compiler_checks(),flush=True)
    print("measured cheap minima, permuted span decisions, transitive coverage checks",
          orbit_cover_controls(),flush=True)
    print("arbitrary complement erasures and field incidence ranks",erasure_and_rank_controls(),flush=True)
    print("literal SAT/UNSAT, decision rows, solver model rows, named model rows",native_controls())
