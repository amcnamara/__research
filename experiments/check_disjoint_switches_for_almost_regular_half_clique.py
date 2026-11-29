"""Check four-socket projections, generic independent half sets and large physical addresses."""

import re
import shutil
import subprocess
from itertools import combinations,product
from math import comb
from random import Random

from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from disjoint_switches_for_almost_regular_half_clique import (
    HalfCliqueClauses, SignedClauseSwitches, addressed_edge_panel, addressed_permission,
    substitute_span_predicates, threshold_span,
)
from check_signed_span_programs_on_fixed_graph_permissions import extensions
from negative_span_witnesses_on_local_tuple_permissions import path_program
from signed_span_programs_on_fixed_graph_permissions import in_span
from witness_pencils import gf_mul


def valid(rows,data,flips):
    return all(any(bool(data.get(abs(lit),False)) ^ (lit < 0) ^ ((i,j) in flips)
                   for j,lit in enumerate(row)) for i,row in enumerate(rows))


def actual_half(switches,flips,wanted):
    executable = shutil.which("z3")
    if not executable:
        raise RuntimeError("the independent graph check requires z3")
    graph = switches.graph(flips)
    names = [f"b{v}" for v in range(len(graph))]
    text = [f"(declare-const {name} Bool)" for name in names]
    all_groups = switches.partition()
    assert sorted(v for group,_ in all_groups for v in group) == list(range(len(graph)))
    assert sum(bound for _,bound in all_groups) == len(graph)//2
    for i,neighbors in enumerate(graph):
        text.extend(f"(assert (or (not {names[i]}) (not {names[j]})))" for j in neighbors if i < j)
    for group,cap in all_groups:
        sites = set(group)
        degrees = {len(graph[i] & sites) for i in group}
        if 2*cap == len(group) and len(degrees) == 1 and 0 not in degrees:
            # Saturation of a positive regular component makes every edge cross the chosen half.
            for a in group:
                text.extend(f"(assert (or {names[a]} {names[b]}))"
                            for b in graph[a] & sites if a < b)
        else:
            text.append(f"(assert ((_ at-least {cap}) {' '.join(names[i] for i in group)}))")
    text.append("(check-sat)")
    if wanted:
        text.append("(get-value ("+" ".join(names)+"))")
    result = subprocess.run([executable,"-in"],input="\n".join(text),check=True,
                            text=True,capture_output=True).stdout
    assert result.splitlines()[0] == ("sat" if wanted else "unsat")
    if wanted:
        values = re.findall(r"\(b(\d+) (true|false)\)",result)
        assert len(values) == len(graph)
        return switches.decode({int(v) for v,b in values if b == "true"},flips)
    return None


def direct_formulas():
    trials = signs = decoded = yes = no = 0
    formulas = [(),((1,1,1),),((1,1,1),(-1,-1,-1)),((1,2,3),(-1,-2,-3)),
                ((1,-1,2),(3,3,3),(-3,2,-2))]
    for formula in formulas:
        compiler = SignedClauseSwitches(formula)
        bits = sorted({abs(v) for row in formula for v in row})
        old = [dict(zip(bits,word)) for word in product(range(2),repeat=len(bits))]
        slots = tuple((g,j) for g in range(len(formula)) for j in range(3))
        for flips in [set(),*({v} for v in slots)]:
            found = [a for a in old if valid(formula,a,flips)]
            graph = compiler.graph(flips)
            assert [len(row) for row in graph] == [2]*(compiler.size//4)+[3]*(3*compiler.size//4)
            for a in found:
                word = compiler.witness(a,flips)
                assert all(not graph[v] & word for v in word)
                answer = compiler.decode(word,iter(flips))
                assert valid(formula,answer,flips)
                decoded += 1
            independent = actual_half(compiler,flips,bool(found))
            if independent is None:
                no += 1
            else:
                yes += 1
                assert valid(formula,independent,flips)
            trials += 1
            signs += len(old)
    return trials,signs,decoded,yes,no


def source_clique(side,mask):
    edges = list(combinations(range(1,side+1),2))
    for selected in combinations(range(1,side+1),side//2):
        if all(mask >> i & 1 for i,(a,b) in enumerate(edges) if a in selected and b in selected):
            return selected
    return None


def switch_checks():
    rng = Random(3033)
    switches = graphs = lifted = native_decisions = edges = 0
    largest = 0
    for side in (4,6,8):
        source = HalfCliqueClauses(side)
        compiler = SignedClauseSwitches(source.rows)
        largest = compiler.size
        base = compiler.graph()
        endpoints = set()
        for i,slot in enumerate(source.slots):
            changed = compiler.graph({slot})
            diff = {(a,b) for a,row in enumerate(base) for b in row ^ changed[a] if a < b}
            scope = {v for e in diff for v in e}
            assert len(diff) == len(scope) == 4 and not scope & endpoints
            endpoints.update(scope)
            assert all(len(changed[v]) == len(base[v]) for v in scope)
            positive,negative = compiler.positive_representatives(slot)
            assert set((positive,negative)) <= diff
            assert positive[1] in base[positive[0]] and negative[1] not in base[negative[0]]
            switches += 1
        length = len(source.edges)
        trials = range(1 << length) if side == 4 else (
            0,1,(1 << length)-1,*(rng.randrange(1 << length) for _ in range(12)))
        for mask in trials:
            f = source.flips(mask)
            graph = compiler.graph(f)
            assert all(len(row) == (2 if a < compiler.size//4 else 3) for a,row in enumerate(graph))
            for i,slot in enumerate(source.slots):
                for val,(a,b) in enumerate(compiler.positive_representatives(slot)):
                    assert int(b not in graph[a]) == (mask >> i & 1) ^ val
                    edges += 1
            target = source_clique(side,mask)
            if target is not None:
                data = source.assignment(target)
                assert valid(source.rows,data,f)
                word = compiler.witness(data,f)
                decoded = compiler.decode(word,f)
                assert set(target) == {v for v in range(1,side+1) if decoded[v]}
                lifted += 1
            if (side == 4 and mask in (0,1,3,63)) or (side == 6 and mask in (0,(1 << length)-1)):
                arbitrary = actual_half(compiler,f,target is not None)
                if target is not None:
                    selected = {v for v in range(1,side+1) if arbitrary[v]}
                    assert len(selected) >= side//2
                    assert all(mask >> i & 1 for i,(a,b) in enumerate(source.edges) if a in selected and b in selected)
                native_decisions += 1
            graphs += 1
    return switches,graphs,lifted,native_decisions,edges,largest


def span_checks():
    rng = Random(3033)
    source = HalfCliqueClauses(4)
    compiler = SignedClauseSwitches(source.rows)
    representatives = [compiler.positive_representatives(slot) for slot in source.slots]
    counts = rank_pairs = 0
    programs = [path_program([((i,0),(j,1)) for i,j in ((0,1),(3,5))])]
    programs.extend(([1,0,0],[(rng.choice([None,*product(range(6),range(2))]),
                               tuple(rng.randrange(7) for _ in range(3))) for _ in range(9)])
                    for _ in range(8))
    for x in range(64):
        graph = compiler.graph(source.flips(x))
        pairs = [e for pair in representatives for e in pair]
        y = sum(int(b not in graph[a]) << i for i,(a,b) in enumerate(pairs))
        for target,rows in programs:
            monotone = [(None if label is None else (2*label[0]+1-label[1],1),v) for label,v in rows]
            old = [v for label,v in rows if label is None or (x >> label[0] & 1) == label[1]]
            new = [v for label,v in monotone if label is None or (y >> label[0] & 1)]
            assert old == new
            counts += len(old)
            for prime in (2,3,5,7):
                assert in_span((target,rows),x,prime) == in_span((target,monotone),y,prime)
                rank_pairs += 1
    return counts,rank_pairs


def whole_slice_thresholds():
    tests = descended = whole = 0
    for m in range(1,8):
        for threshold in range(m+2):
            plain = threshold_span(range(m),threshold,lambda a,b:a*b % 17)
            binary = extensions(threshold_span(range(m),threshold,lambda a,b:gf_mul(a,b,0b1011)),0b1011)
            for x in range(1 << m):
                wanted = x.bit_count() >= threshold
                assert in_span(plain,x,17) == in_span(binary,x,2) == wanted
                tests += 1
                descended += 1
    n = 6
    pairs = tuple(combinations(range(n),2))
    degree = (2,2,3,3,3,3)
    program = path_program([((0,0),(3,1)),((2,0),(8,1)),((4,1),(1,0))])
    predicates = {}
    for label,_ in program[1]:
        i,positive = label
        if not positive:
            a,_ = pairs[i]
            others = [j for j,e in enumerate(pairs) if a in e and j != i]
            predicates[label] = threshold_span(others,n-1-degree[a],lambda x,y:x*y%7)
    combined = substitute_span_predicates(program,predicates)
    assert all(a is None or a[1] for a,_ in combined[1])
    for x in range(1 << len(pairs)):
        if tuple(sum(not (x >> j & 1) for j,e in enumerate(pairs) if a in e) for a in range(n)) == degree:
            assert in_span(combined,x,7) == in_span(program,x,7)
            whole += 1
    everything = (1 << len(pairs))-1
    assert in_span(combined,everything,7) and not in_span(program,everything,7)
    return tests,descended,whole,len(combined[1])


def validate_rows(rows,values):
    return all(any(bool(values[abs(v)]) ^ (v < 0) for v in clause) for clause in rows)


def numbered_print_checks():
    rng = Random(3033)
    small = permissions = large = 0
    for n in (4,6):
        host = PermissionHost(n,n//2)
        vertices = set(range(1,n//2+1))
        bits = host.lift(vertices)
        graph = [int(a in vertices and b in vertices) for a,b in host.network.edges]
        pins = list(host.printed_permissions(graph))
        for i,(a,b) in enumerate(host.network.edges):
            start,rows,values = addressed_permission(n,i,graph[i],graph[i])
            assert rows == pins[start-len(host.clauses):start-len(host.clauses)+8]
            assert host.permissions[i] == 324*i+6 and bits[host.permissions[i]] == graph[i]
            assert validate_rows(rows,values)
            permissions += 8
            for g,copy,h in product(range(3),range(6),range(6)):
                start,rows,values = addressed_edge_panel(i,int(a in vertices),int(b in vertices),g,copy,h)
                assert host.clauses[start:start+5] == rows
                assert all(bits[v] == x for v,x in values.items()) and validate_rows(rows,values)
                small += len(rows)
    source = HalfCliqueClauses(4)
    compiler = SignedClauseSwitches(source.rows)
    f = source.flips(1)
    word = compiler.witness(source.assignment({1,2}),f)
    graph = compiler.graph(f)
    n = compiler.size
    last_address = 0
    for a,b in [(0,1),(n-2,n-1),*(sorted(rng.sample(range(n),2)) for _ in range(4096))]:
        # Lexicographic, zero-based index of (a,b) in combinations(range(n),2).
        index = a*(2*n-a-1)//2+b-a-1
        assert 0 <= index < comb(n,2)
        start,rows,values = addressed_permission(n,index,b not in graph[a],a in word and b in word)
        assert validate_rows(rows,values)
        last_address = max(last_address,start+8)
        _,panel,atoms = addressed_edge_panel(index,int(a in word),int(b in word),
                                            rng.randrange(3),rng.randrange(6),rng.randrange(6))
        assert validate_rows(panel,atoms)
        large += len(rows)+len(panel)
    expected = 154*24*(7*comb(n,2)+1)+8*comb(n,2)
    assert last_address == expected
    return small,permissions,n,large,last_address


if __name__ == "__main__":
    print("general formula decisions, assignment comparisons, named lifts, SAT/UNSAT",
          direct_formulas(),flush=True)
    print("disjoint switches, graph words, lifts, independent decisions, dual rails, largest graph",
          switch_checks(),flush=True)
    print("identical available row comparisons and equal field decisions",span_checks(),flush=True)
    print("prime and descended thresholds, fixed-degree composite decisions, substituted rows",whole_slice_thresholds(),flush=True)
    print("literal core and permission rows, large side, sampled rows and final numbered clause",
          numbered_print_checks())
