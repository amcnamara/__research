"""Check positive matching substitutions, connected cycle images and original proof semantics."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_fixed_rup_on_original_numbered_half_clique_prints import stock
from check_one_stock_file_on_minimal_missing_matchings import (
    N8_PROOF, STOCK_SOURCE, dimacs_rows, written_checker,
)
from fixed_stock_file_for_matching_shore_degrees import build as degree_file, degree_tests
from one_permissive_pivot_file_for_minimal_missing_matchings import build as permutation_file
from width_three_consequences_of_numbered_clique_panels import public_host


def slots(k, size, degree, joined, extra=0):
    """Each image edge gets one positive source bit, or a fixed one in the padding block."""
    if not 2 <= degree <= size or (extra and extra < degree):
        raise ValueError("need a shift-one cycle in every block")
    sizes = [size]*k + ([extra] if extra else [])
    starts = [0]
    for s in sizes:
        starts.append(starts[-1]+s)
    owners = {}
    for i,s in enumerate(sizes):
        for j in (range(k) if i < k else [k]):
            for u in range(s):
                for delta in range(degree):
                    v = (u+delta) % s
                    origin = (i+1) % len(sizes) if joined and u == v == 0 else i
                    cell = starts[origin]+u, starts[j]+v
                    assert cell not in owners
                    owners[cell] = (k*i+j) if i < k else None
    return starts[-1], owners


def apply_slots(template, matrix):
    n, owners = template
    rows = [0]*n
    for (i,j), e in owners.items():
        if e is None or matrix >> e & 1:
            rows[i] |= 1 << j
    return rows


def source_rows(k, matrix):
    return [(matrix >> (i*k)) & ((1<<k)-1) for i in range(k)]


def hall_size(rows):
    n = len(rows)
    unions = [0]
    deficiency = 0
    for r in rows:
        unions.extend([r | v for v in unions])
    for mask, neighbors in enumerate(unions):
        deficiency = max(deficiency, mask.bit_count()-neighbors.bit_count())
    return n-deficiency


def matching(rows):
    owner = {}

    def visit(i, seen):
        available = rows[i]
        while available:
            bit = available & -available
            available ^= bit
            if bit not in seen:
                seen.add(bit)
                if bit not in owner or visit(owner[bit],seen):
                    owner[bit] = i
                    return True
        return False

    for i in range(len(rows)):
        visit(i,set())
    return {(i, col.bit_length()-1) for col,i in owner.items()}


def components(rows):
    n = len(rows)
    adjacent = [set() for _ in range(2*n)]
    for i,row in enumerate(rows):
        for j in range(n):
            if row >> j & 1:
                adjacent[i].add(n+j)
                adjacent[n+j].add(i)
    unseen = set(range(2*n))
    result = []
    while unseen:
        queue = [unseen.pop()]
        for v in queue:
            for w in adjacent[v]:
                if w in unseen:
                    unseen.remove(w)
                    queue.append(w)
        result.append(len(queue))
    return sorted(result), [len(a) for a in adjacent]


def pack_rows(rows):
    return sum(v << (len(rows)*i) for i,v in enumerate(rows))


def permutation_mask(p):
    return sum(1 << (len(p)*i+j) for i,j in enumerate(p))


def check_matrices(k, matrices, plans):
    prepared = [(b,d,joined,extra,slots(k,b,d,joined,extra)) for b,d,joined,extra in plans]
    counts = Counter()
    for x in matrices:
        nu = hall_size(source_rows(k,x))
        for b,d,joined,extra,template in prepared:
            rows = apply_slots(template,x)
            n = len(rows)
            got = matching(rows)
            value = len(got)
            assert len({i for i,j in got}) == len({j for i,j in got}) == value
            assert all(rows[i] >> j & 1 for i,j in got)
            if not joined:
                assert value == b*nu+extra
            elif not extra and b > k//2:
                assert (value==n) == (nu==k)
            else:
                assert value <= b*nu+extra+k+bool(extra)
                assert nu != k or value == n
            if nu == k and x.bit_count() == k:
                sizes, degrees = components(rows)
                assert min(degrees) == max(degrees) == d
                assert len(sizes) == (1 if joined else k+bool(extra))
                assert all(a or b for a,b in degree_tests(n,pack_rows(rows))) == (n <= 2*d)
                counts["regular images"] += 1
            counts["Hall and matching comparisons"] += 1
    return counts


def sharp_cases():
    witness = 0xf1f1
    assert hall_size(source_rows(4,witness)) == 3
    assert [len(matching(apply_slots(slots(4,b,2,joined),witness)))
            for b,joined in ((2,False),(2,True),(3,True))] == [6,8,11]
    checked = 0
    for b in range(2,9):
        for k in (2*b,2*b+1,2*b+3):
            restricted = set(range(1,2*b,2))
            x = sum(1 << (k*i+j) for i in range(k) for j in range(k)
                    if i not in restricted or j<b-1)
            assert len(matching(source_rows(k,x))) == k-1
            for d in range(2,b+1):
                assert len(matching(apply_slots(slots(k,b,d,True),x))) == k*b
                exact_size = k//2+1
                assert len(matching(apply_slots(slots(k,exact_size,d,True),x))) < k*exact_size
                checked += 1
    return checked


def graph_permissions(rows):
    n = len(rows)
    values = []
    for i,j in combinations(range(2*n+2),2):
        if j >= 2*n:
            enabled = False
        elif j < n or i >= n:
            enabled = True
        else:
            enabled = not (rows[i] >> (j-n) & 1)
        values.append(int(enabled))
    return values


def original_permissions():
    k = 3
    source = permutation_mask(range(k))
    changed = source ^ (1 << 8)
    template = slots(k,2,2,True)
    rows, repaired = (apply_slots(template,x) for x in (source,changed))
    n = len(rows)
    host = public_host(2*n+2)
    packets = list(host.printed_permissions(graph_permissions(rows)))
    fixed = list(host.printed_permissions(graph_permissions(repaired)))
    changed_switches = [i for i,(a,b) in enumerate(zip(packets,fixed,strict=True)) if a!=b]
    assert len(changed_switches) == 4 and all(i%8==7 for i in changed_switches)
    for i in changed_switches:
        z,a,b = packets[i]
        assert a>0 and fixed[i] == (z,-a,b)
        assert (-a,b,b+1) in packets[i-7:i]
    assert components(rows) == ([2*n],[2]*(2*n))
    assert len(matching(rows)) == n and not all(a or b for a,b in degree_tests(n,pack_rows(rows)))
    left = next(i for i,v in enumerate(repaired) if not v)
    word = host.lift({left+1,*range(n+1,2*n+1)})
    word.extend(bytes(3*len(host.permissions)))
    def loss(clauses):
        return sum(not any(word[abs(x)] == (x>0) for x in row) for row in clauses)
    assert loss(host.clauses) == loss(fixed) == 0
    negative_loss = loss(packets)
    digest = sha256(word[1:]).hexdigest()
    assert negative_loss == 2 and changed_switches == [79, 423, 479, 487]
    assert digest == "930d0fc2317f6f2480472e05432e7dba3dcf402d6d3f090c05a93aab1d917c5c"
    return n, len(host.clauses)+len(fixed), changed_switches, negative_loss, digest


def protected_file_controls(upstream, folder):
    assert sha256((upstream/"drat-trim.c").read_bytes()).hexdigest()==STOCK_SOURCE
    stock_reader = upstream/"drat-trim"
    first_reader = written_checker(upstream,folder)
    host, old, _ = permutation_file(3)
    old_path = folder/"minimal.drat"
    old.dump(old_path)
    assert sha256(old_path.read_bytes()).hexdigest()==N8_PROOF
    host, new, _ = degree_file(3)
    new_path = folder/"degree.drat"
    new.dump(new_path)
    assert not any(deletion for deletion,_ in new.ops)
    assert sha256(new_path.read_bytes()).hexdigest()=="c4d1b1c59a2ff4ce677687f699fc221e67831d0c63c6251ca91ea255253943f9"
    signs = tuple(host.printed_permissions([0]*len(host.permissions)))
    protected = {frozenset(row) for i,row in enumerate(signs) if i%8<7}
    assert all(frozenset(row) not in protected for deletion,row in old.ops if deletion)
    prefix = (f"p cnf {len(host.fields)+3*len(host.permissions)} {len(host.clauses)+len(signs)}\n".encode()
              + dimacs_rows(host.clauses))
    diagonal = permutation_mask(range(3))
    expected = {"minimal": (True,False,False,False), "cycle":(False,False,True,True),
                "repair":(False,False,False,False)}
    reports = {}
    for label, matrix in (("minimal",diagonal),("cycle",511^diagonal),("repair",diagonal^1)):
        rows = source_rows(3,matrix)
        raw = list(host.printed_permissions(graph_permissions(rows)))
        cnf = folder/(label+".cnf")
        cnf.write_bytes(prefix+dimacs_rows(raw))
        verdicts, alternate = [], []
        for proof in (old_path,new_path):
            for reader in (stock_reader,first_reader):
                success, lines = stock(reader,cnf,proof,("-f","-I"))
                verdicts.append(success)
                alternate.append(sum("RAT check on proof pivot failed" in line for line in lines))
        assert tuple(verdicts) == expected[label], (label, verdicts, alternate)
        if label=="minimal":
            assert alternate[0] == 6 and alternate[1] == 1
        reports[label] = tuple(verdicts), tuple(alternate), sha256(cnf.read_bytes()).hexdigest()[:16]
    return len(host.clauses)+len(signs),reports


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--side-four",action="store_true")
    parser.add_argument("--physical",action="store_true")
    parser.add_argument("--drat",type=Path)
    options = parser.parse_args()
    if options.physical:
        print("Connected sparse negative, one source edit, original signed word", original_permissions(),flush=True)
    if options.drat:
        with TemporaryDirectory() as folder:
            print("Stock and designated pivot verdicts",protected_file_controls(options.drat,Path(folder)),flush=True)
    if options.physical or options.drat:
        return
    counts = Counter()
    for k in (2,3,4):
        rng = Random(622041+k)
        boards = range(1<<(k*k)) if k<4 or options.side_four else sorted(
            {rng.getrandbits(k*k) for _ in range(300)} | {permutation_mask(p) for p in permutations(range(k))})
        plans = [(2,2,False,0),(2,2,True,0),(3,2,True,0),(3,3,True,0)]
        if k<4:
            plans += [(2,2,True,3),(3,3,True,4)]
        counts.update(check_matrices(k,boards,plans))
    print("Independent Hall controls",dict(counts),flush=True)
    print("Near-deficient sources moving to a perfect connected-substitution input",sharp_cases())


if __name__=="__main__":
    main()
