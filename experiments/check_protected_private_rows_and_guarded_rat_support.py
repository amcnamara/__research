"""Actual signed DRAT files, private-row guards and the monotone upward closure."""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, perm
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph, value
from check_fixed_rup_on_original_numbered_half_clique_prints import parse_dimacs, stock, verify_positive
from check_first_negation_on_total_bipartite_matching import rank_by_augmentation
from check_rat_pivot_coverage_and_disjoint_matching_routes import at, check_addition, replay_with_pins
from fixed_rup_proofs_on_numbered_triangle_free_residuals import make_fixed_rup, write_dimacs
from monotone_predicates_in_two_use_signed_horn_regions import FALSE, TRUE, Monotone
from pinned_gate_sign_cnf import zero_pad_rows
from restricting_fixed_rat_proofs_on_numbered_permissions import restricted, stream_conditions, supported_acceptance
from width_three_consequences_of_numbered_clique_panels import public_host


def membership(circuit, base, guards, word):
    return value(circuit,base,word) and all(
        not (word >> (index-1) & 1) or value(circuit,wire,word) for index,wire in guards.items())


def audit_subsets(circuit, base, guards):
    target, root = supported_acceptance(circuit,base,guards)
    accepted = {word for word in range(1 << circuit.inputs) if membership(circuit,base,guards,word)}
    for word in range(1 << circuit.inputs):
        assert value(target,root,word) == any(sub & word == sub for sub in accepted)
    return accepted


def support_tests():
    rng = Random(12062026)
    cases = 0
    for n in range(1,7):
        for _ in range(50):
            circuit = Monotone(n)
            wires = [FALSE, TRUE, *range(1,n+1)]
            for _ in range(4*n):
                a,b = rng.choices(wires,k=2)
                wires.append(circuit.gate(rng.choice(("and","or")),a,b))
            guards = {i:rng.choice(wires) for i in range(1,n+1) if rng.randrange(4)}
            audit_subsets(circuit,rng.choice(wires),guards)
            cases += 1 << n
    for n in range(1,13):
        circuit = Monotone(n)
        guards = {i:i-1 for i in range(1,n+1)}
        target, root = supported_acceptance(circuit,n,guards)
        current = (1 << n)-1
        for i in range(n):
            assert current == ((1 << n)-(1 << i)) and current >> (n-1) == 1
            current &= current << 1
        assert not current and root == FALSE and not value(target,root,(1 << n)-1)
    print("exhaustive subinput searches and maximal cascade lengths",cases,tuple(range(1,13)),flush=True)


def projected_replay(raw, steps, pins):
    # Independent, concrete unit propagation; a projected false private pivot demands RUP.
    live = Counter(frozenset(c) for c in raw)
    for op,row in steps:
        key = frozenset(row)
        if op == "del":
            if live[key]:
                live[key] -= 1
            continue
        goal = restricted(key,pins)
        if goal is not None:
            deck = [c for raw_row, count in live.items() if count and (c := restricted(raw_row,pins)) is not None]
            pivot = row[0] if row and op == "rat" and row[0] in goal else None
            if not check_addition(deck,goal,pivot):
                return False
        live[key] += 1
    return True


def guarded_streams():
    rng = Random(120604)
    pads, switches, witnesses, pins = [], [], {}, set()
    for z,a,b,c in ((1,2,3,4),(5,6,7,8),(9,10,11,12)):
        packet = list(zero_pad_rows((a,b,c)))
        pads.extend(packet)
        for p in (a,b,c):
            witnesses[p] = next(row for row in packet if -p in row and sum(lit<0 for lit in row) == 1)
            pins.add(-p)
        switches.append(((-z,-a,b),(-z,a,b)))
    tail = [(20,21),(20,-21),(-20,21),(-20,-21)]
    end = [("rup",(20,)),("rup",())]
    stats = Counter()
    rows = [*pads,*tail]

    def run(fixed,steps):
        logic, base, guards = stream_conditions(fixed,switches,steps,pins,witnesses=witnesses,guard_opponents=True)
        accepted = audit_subsets(logic,base,guards)
        for word in range(8):
            raw = [*fixed, *(pair[word>>i & 1] for i,pair in enumerate(switches))]
            old = replay_with_pins(raw,steps,set())
            checked = projected_replay(raw,steps,pins)
            assert checked == (word in accepted)
            assert not old or checked
            stats[old,checked] += 1
        return accepted

    assert run(rows,[("rat",(1,)),*end]) == {0,2,4,6}
    assert run(rows,[("rup",(-1,)),*end]) == {1,3,5,7}
    # All three conditional opponents are live in the same file and remain independently priced.
    assert run(rows,[("rat",(i,)) for i in (1,5,9)]+end) == {0}
    # Negative private pivot is satisfied; duplicate original spelling survives one deletion.
    w = witnesses[2]
    assert run([*rows,w],[("del",w),("rat",(-2,)),("rat",(2,1)),*end]) == set()
    # A tautological resolvent is free, a pivot with no opponents is free.
    assert run([*rows,(-13,14)],[("rat",(13,-14)),("rat",(15,)),*end]) == set(range(8))
    # A refutation can learn a second identical original row, erase one, and use the survivor.
    run(rows,[("rup",w),("del",w),("rat",(2,1)),*end])
    try:
        stream_conditions(rows,switches,[("del",w),("rat",(2,)),*end],pins,
                          witnesses=witnesses,guard_opponents=True)
    except ValueError as err:
        assert "live opponent" in str(err)
    else:
        raise AssertionError("an erased private witness was accepted")
    for _ in range(150):
        extra = [tuple(v if rng.getrandbits(1) else -v for v in rng.sample(range(1,17),rng.randint(1,4)))
                 for _ in range(4)]
        fixed = [*rows,*extra,rng.choice(switches)[1]]
        steps = []
        for _ in range(4):
            if rng.randrange(4) == 0:
                steps.append(("del",rng.choice(extra+[pair[rng.getrandbits(1)] for pair in switches])))
            else:
                clause = tuple(v if rng.getrandbits(1) else -v for v in rng.sample(range(1,17),rng.randint(1,3)))
                steps.append((rng.choice(("rat","rat","rup")),clause))
        run(fixed,steps+end)
    print("raw and projected guarded file outcomes",dict(stats),flush=True)


def low_hit_matchings():
    rng = Random(612291)
    tails = routed = 0
    for n in (2,3,4,5):
        matchings = [sum(1<<(i*n+j) for i,j in enumerate(p)) for p in permutations(range(n))]
        masks = range(1<<(n*n)) if n<=3 else [rng.getrandbits(n*n) for _ in range(120)]
        for mask in masks:
            hits = [(m & mask).bit_count() for m in matchings]
            for t in range(1,n+1):
                # Union bound for including t specified destructive cells.
                observed = sum(h >= t for h in hits)
                assert observed*perm(n,t) <= len(matchings)*comb(mask.bit_count(),t)
                tails += 1
        if n<=3:
            for mask in (0,1,matchings[0],(1<<(n*n))-1,rng.getrandbits(n*n)):
                for t in range(n+1):
                    possible = set(m & mask for m in matchings if (m & mask).bit_count()<=t)
                    for x in range(1<<(n*n)):
                        enabled = any(s & x == s and rank_by_augmentation(n,(x & ~mask)|s)==n for s in possible)
                        truth = any(x & m == m and (m & mask).bit_count()<=t for m in matchings)
                        assert enabled == truth
                        routed += 1
    print("destructive-cell tail bounds and sound truncated matching circuits",tails,routed,flush=True)


def core_restrictions():
    n = 4
    orders = list(permutations(range(n)))
    rng = Random(90418)
    installed = tails = 0
    for t in (2,3):
        masks = [0,(1<<(n*n))-1,15,0x1111,0x8421,0xf033,0x8d2b]
        frequencies = Counter()
        observed = Counter()
        core_orders = list(permutations(range(t)))
        for rows,cols in product(orders,repeat=2):
            outside = sum(1<<(rows[i]*n+cols[i]) for i in range(t,n))
            for ordering in core_orders:
                sample = sum(1<<(rows[i]*n+cols[j]) for i,j in enumerate(ordering))
                frequencies[outside|sample] += 1
                for mask in masks:
                    observed[mask,(sample & mask).bit_count()] += 1
        assert len(frequencies) == len(orders) and len(set(frequencies.values())) == 1
        total = sum(frequencies.values())
        for mask in masks:
            for r in range(1,t+1):
                hits = sum(observed[mask,j] for j in range(r,t+1))
                assert hits*perm(n,r)**2 <= total*comb(t,r)*mask.bit_count()**r
                tails += 1
        for _ in range(4):
            rows,cols = rng.choice(orders),rng.choice(orders)
            outside = sum(1<<(rows[i]*n+cols[i]) for i in range(t,n))
            for bits in range(1<<(t*t)):
                core = sum((bits>>(i*t+j)&1)<<(rows[i]*n+cols[j]) for i,j in product(range(t),repeat=2))
                assert rank_by_augmentation(n,outside|core) == n-t+rank_by_augmentation(t,bits)
                installed += 1
    print("uniform residual matching laws, hit tails, installed matrix ranks",2,tails,installed,flush=True)


def fixed_files(host, directory):
    e = list(combinations(range(8),2)).index((0,4))
    z = host.permissions[e]
    a = len(host.fields)+1+3*e
    b,c = a+1,a+2
    packet = list(host.printed_permissions([1]*len(host.permissions)))[8*e:8*e+7]
    one = next(row for row in packet if set(row) == {-a,b,c})
    body = [row for row in host.clauses if any(abs(lit) == z for lit in row)]
    assert len(body) == 7 and len(packet) == 7
    full = make_fixed_rup(8,forbidden_size=4).drat().splitlines(keepends=True)
    def suffix(omit):
        return b"".join(line for line in full if not any(abs(int(i)) in omit for i in line.split()))
    no_product = suffix({z})
    no_pad = suffix({a,b,c})
    assert no_product.count(b"\n") == 122238 and no_pad.count(b"\n") == 122253
    fresh = len(host.fields)+3*len(host.permissions)+1
    denial_prefix = [(-a,-b),(-a,b),(-a,),(a,-b),(-b,)]
    def make(name,removed,first,tail):
        deletions = "".join("d "+" ".join(map(str,(*row,0)))+"\n" for row in removed)
        additions = "".join(" ".join(map(str,(*row,0)))+"\n" for row in first)
        file = directory/(name+".drat")
        file.write_bytes((deletions+additions).encode()+tail)
        return file
    files = {
        "enabled-product":make("enabled-product",body,[(z,)],no_product),
        "denied-product":make("denied-product",body,[*denial_prefix,(fresh,z),(-z,)],no_product),
        "enabled-private":make("enabled-private",[one],[(-a,)],no_pad),
        "denied-private":make("denied-private",[one],[(a,)],no_pad)}
    unguarded = make("unguarded-negative-product",body,[*denial_prefix,(-z,)],no_product)
    return z,a,b,c,packet,one,body,files,unguarded


def native_controls(directory,checkers):
    host = public_host(8)
    z,a,b,c,pad,one,body,files,unguarded = fixed_files(host,directory)
    diagonal = (1<<0)|(1<<4)|(1<<8)
    cells = Counter()
    for missing,repair in product((False,True),repeat=2):
        bits = (diagonal ^ int(repair)) | (int(missing)<<1)
        graph = co_graph(3,bits)
        cnf = directory/f"raw-{bits}.cnf"
        write_dimacs(cnf,host,graph)
        _,raw = parse_dimacs(cnf)
        switch = (-z,a if missing else -a,b)
        assert switch in raw and len(raw)-1 == 728336
        assert all(raw.count(row)==1 for row in [*pad,*body])
        intact = [*pad,switch]
        assert check_addition(intact,(z,),z) == (not missing) and not at(intact,(z,))
        local = [row for row in intact if row != one]
        for sign in (-1,1):
            assert check_addition(local,(sign*a,),sign*a) == ((sign>0) == missing)
            assert not at(local,(sign*a,))
        if repair:
            chosen = verify_positive(raw,host,graph,8)
            word = host.lift({v+1 for v in chosen})
            word.extend(bytes(3*len(graph)))
            assert word[a] == word[b] == word[c] == 0
            assert all(any(bool(word[abs(lit)]) == (lit>0) for lit in row) for row in raw[1:])
        for name,proof in files.items():
            aligned = name.startswith("denied") == missing
            expected = aligned and not repair
            if checkers:
                success,log = stock(checkers/"drat-trim",cnf,proof,("-f","-I"))
                assert success == expected, (name,missing,repair,log[-8:])
                if expected:
                    assert any("1 RAT lemmas in core" in line for line in log)
                    passed,rlog = stock(checkers/"drat-trim",cnf,proof,("-f","-U","-I"))
                    assert not passed, (name,rlog[-8:])
                if not aligned:
                    line = 2 if name.endswith("private") else 14 if missing is False else 8
                    assert any(f"failed at proof line {line} " in text for text in log)
            cells[name,expected] += 1
        if checkers and not repair:
            # Without the fresh opponent unrestricted DRAT can switch to a vacuous RAT.
            test,_ = stock(checkers/"drat-trim",cnf,unguarded,("-f","-I"))
            rup,_ = stock(checkers/"drat-trim",cnf,unguarded,("-f","-U","-I"))
            assert test and rup == missing
        print("native sign and repair, common product-file outcomes, one-deletion outcomes",
              missing,repair,[(name.startswith("denied")==missing and not repair) for name in files],flush=True)
    print("numbered physical variables, original surviving clauses", (z,a,b,c),(728336-len(body),728335),
          "stock checks",sum(cells.values()) if checkers else 0,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker-dir",type=Path,default=os.getenv("PNP_RUP_CHECKER"))
    args = parser.parse_args()
    support_tests()
    guarded_streams()
    low_hit_matchings()
    core_restrictions()
    with TemporaryDirectory() as folder:
        native_controls(Path(folder),args.checker_dir)
