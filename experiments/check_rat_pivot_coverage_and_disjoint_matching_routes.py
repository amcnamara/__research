"""Audit RUP/RAT restriction and actual signed DRAT files on the two-shore printer."""

import argparse
from collections import Counter
from itertools import combinations, product
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from bounded_resolution_on_partial_permission_inputs import propagate
from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph, value
from check_first_negation_on_total_bipartite_matching import rank_by_augmentation
from check_fixed_rup_on_original_numbered_half_clique_prints import parse_dimacs, stock, verify_positive
from fixed_rup_proofs_on_numbered_triangle_free_residuals import make_fixed_rup, write_dimacs
from restricting_fixed_rat_proofs_on_numbered_permissions import restricted, restricted_stream_circuit, routes, safe_pins
from width_three_consequences_of_numbered_clique_panels import public_host


def at(deck, row):
    return any(-v in row for v in row) or propagate(deck, [-v for v in row])[0] is None


def check_addition(deck, row, pivot=None):
    if at(deck,row):
        return True
    return pivot is not None and all(at(deck,set(row) | (set(d)-{-pivot})) for d in deck if -pivot in d)


def replay_with_pins(original, steps, pins):
    """Perform deletions by raw spelling before applying the restriction to the live multiset."""
    live = Counter(frozenset(c) for c in original)
    for op,row in steps:
        c = frozenset(row)
        if op == "del":
            if live[c]:
                live[c] -= 1
            continue
        goal = restricted(c,pins)
        if goal is not None:
            pivot = row[0] if op == "rat" and row else None
            if pivot is not None and pivot not in goal:
                raise ValueError("candidate lost its pivot")
            deck = [r for d,count in live.items() if count and (r := restricted(d,pins)) is not None]
            if not check_addition(deck,goal,pivot):
                return False
        live[c] += 1
    return True


def restriction_tests():
    rng = Random(630019)
    # A separate satisfiable-under-UP contradiction gives each successful prefix a genuine ending.
    tail = [(10,11),(10,-11),(-10,11),(-10,-11)]
    variables = (1,2,3,4,5,6,7,8)
    switches = [((-1,-2,3),(-1,2,3)),((-4,-5,6),(-4,5,6))]
    stats = Counter()
    for _ in range(200):
        rows = [tuple(v if rng.getrandbits(1) else -v for v in rng.sample(variables,rng.randint(1,3)))
                for _ in range(4)]
        fixed = [*tail,*rows]
        if rng.getrandbits(1):
            fixed.append(switches[0][1])  # conditional duplicate with the same raw spelling
        steps = []
        for _ in range(rng.randint(2,6)):
            if rng.randrange(3) == 0:
                target = rng.choice([*rows,*switches[0],*switches[1]])
                steps.append(("del",target))
            else:
                row = tuple(v if rng.getrandbits(1) else -v for v in rng.sample(variables,rng.randint(1,4)))
                steps.append((rng.choice(("rup","rat")),row))
        steps += [("rup",(10,)),("rup",())]
        pivots = {row[0] for op,row in steps if op == "rat"}
        choices = [safe_pins(s,pivots) for s in ((1,2,3),(4,5,6))]
        for marked_word in range(1 << choices.count(None)):
            base = list(fixed)
            free = []
            pins = set()
            pos = 0
            for pair,restriction in zip(switches,choices,strict=True):
                if restriction is None:
                    base.append(pair[marked_word >> pos & 1])
                    pos += 1
                else:
                    pins.update(restriction)
                    free.append(pair)
            circuit, root = restricted_stream_circuit(base,free,steps,pins)
            for word in range(1 << len(free)):
                raw = [*base, *(pair[word >> j & 1] for j,pair in enumerate(free))]
                old = replay_with_pins(raw,steps,set())
                new = replay_with_pins(raw,steps,pins)
                assert not old or new
                assert value(circuit,root,word) == new
                stats[old,new] += 1
    # A satisfied candidate disappears. An untagged RAT candidate that loses a false
    # pivot need not stay admissible. A formerly optional opponent creates an antitone check.
    assert check_addition([], (1,), 1) and not check_addition([], (), None)
    assert check_addition([], (-3,), -3) and not check_addition([(-1,3)], (-3,), -3)
    assert check_addition([(-1,2)],(1,-2),1)  # blocked resolvent
    assert check_addition([],(-1,),-1)       # no opponents
    for mask in range(1 << 6):
        signs = {v for j,v in enumerate((1,-1,2,-2,3,-3)) if mask >> j & 1}
        choice = safe_pins((1,2,3),signs)
        assert (choice is None) == (1 in signs or 2 in signs or {3,-3} <= signs)
        if choice is not None:
            assert not any(-v in signs for v in choice)
            assert restricted(switches[0][0],choice) is None
            optional = restricted(switches[0][1],choice)
            assert all(-v not in signs for v in optional)
    assert stats[True,True] and stats[False,True] and stats[False,False]
    print("all assignment-preservation and circuit checks (raw, restricted), signed charge patterns",
          dict(stats),64,flush=True)


def inspect_route(route, uncovered):
    t,n = route.small,route.side
    first = {p[0] for p in route.paths}
    last = {p[-1] for p in route.paths}
    interior = [v for p in route.paths for v in p[1:-1]]
    assert len(first) == len(last) == t and not first.intersection(last)
    assert len(interior) == len(set(interior)) and not (first|last).intersection(interior)
    assert all(uncovered >> c & 1 for c in route.positions)
    assert all((p[0],p[-1]) != (q[0],q[-1]) for p,q in combinations(route.paths,2))
    checks = 0
    for word in range(1 << (t*t)):
        small_rank = rank_by_augmentation(t,word)
        big_rank = rank_by_augmentation(n,route.install(word))
        assert big_rank == n-t+small_rank
        checks += 1
    return checks


def route_tests():
    rng = Random(818016)
    checks = Counter()
    for n,t in ((10,2),(12,2),(21,3)):
        shuffled = rng.sample(range(n),n)
        available = sum(1 << (n*i+j) for i,j in enumerate(shuffled))
        route = routes(n,t,available)
        checks[route.kind] += inspect_route(route,available)
    n,t = 60,3
    # Each heavy-shore example exceeds the quantitative threshold and has rank only 8 (<t²).
    for transpose in (False,True):
        available = sum(1 << (i*n+j if not transpose else j*n+i) for i in range(8) for j in range(n))
        assert available.bit_count() > 2*n*t+t**4
        route = routes(n,t,available)
        assert route.kind == ("columns" if transpose else "rows")
        checks[route.kind] += inspect_route(route,available)
    assert routes(10,2,1) is None
    for _ in range(30):
        n,t = 10,2
        cells = rng.sample(range(n*n),rng.randint(2*n*t+t**4+1,n*n))
        available = sum(1 << e for e in cells)
        route = routes(n,t,available)
        checks[route.kind] += inspect_route(route,available)
    print("complete installed matching ranks, disjoint route types",dict(checks),flush=True)


def stock_packets(directory, checkers):
    n = 8
    host = public_host(n)
    e = list(combinations(range(n),2)).index((0,4))
    z = host.permissions[e]
    a = len(host.fields)+1+3*e
    full = make_fixed_rup(n,forbidden_size=4).drat()
    omitted = {a,a+1,a+2}
    suffix = [line for line in full.splitlines(keepends=True)
              if all(abs(int(x)) not in omitted for x in line.split())]
    assert len(suffix) == 122253
    pad = list(host.printed_permissions([1]*len(host.permissions)))[8*e:8*e+7]
    deletions = "".join("d "+" ".join(map(str,(*row,0)))+"\n" for row in pad)
    diagonal = (1 << 0) | (1 << 4) | (1 << 8)
    for missing,repair in product((False,True),repeat=2):
        bits = (diagonal ^ int(repair)) | (int(missing) << 1)
        graph = co_graph(3,bits)
        cnf = directory/f"{bits}.cnf"
        write_dimacs(cnf,host,graph)
        _, raw = parse_dimacs(cnf)
        after = [c for c in raw[1:] if c not in pad]
        assert len(raw)-1 == 728336 and len(after) == 728329
        assert sum(any(abs(x) == a for x in c) for c in after) == 1
        switched = after[len(host.clauses)+8*e]
        assert switched == (-z,a if missing else -a,a+1)
        if repair:
            chosen = verify_positive(raw,host,graph,n)
            word = host.lift({v+1 for v in chosen})
            word.extend(bytes(3*len(graph)))
            word[a] = int(missing)
            assert all(any(bool(word[abs(v)]) == (v>0) for v in c) for c in after)
        for sign in (-1,1):
            aligned = (sign == 1) == missing
            assert check_addition([switched],(sign*a,),sign*a) == aligned
            assert not at([switched],(sign*a,))
            if missing and aligned:
                pin = {-a,-a-1}
                assert restricted((sign*a,),pin) == () and not at([(-z,)],())
            if checkers:
                proof = directory/f"switch-{sign}.drat"
                proof.write_bytes((deletions+f"{sign*a} 0\n").encode()+b"".join(suffix))
                passed,log = stock(checkers/"drat-trim",cnf,proof,("-f","-I"))
                assert passed == (aligned and not repair)
                if passed:
                    assert any("1 RAT lemmas in core" in line for line in log)
                    rup, log = stock(checkers/"drat-trim",cnf,proof,("-f","-U","-I"))
                    assert not rup and any("failed at proof line 8 " in line for line in log)
                if not aligned:
                    assert any("failed at proof line 8 " in line for line in log)
        print("stock RAT switch, missing, repair, physical suffix, surviving original clauses",
              (z,a),missing,repair,len(suffix),len(after),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker-dir",type=Path,default=os.getenv("PNP_RUP_CHECKER"))
    args = parser.parse_args()
    restriction_tests()
    route_tests()
    with TemporaryDirectory() as folder:
        stock_packets(Path(folder),args.checker_dir)
    print("external checker",args.checker_dir or "not requested")
