"""Check partial-input compilers against independent Boolean witnesses and literal SAT."""

import shutil
import subprocess
import tempfile
from itertools import chain, combinations, islice, product
from random import Random

from check_active_cut_certificates_on_clique_inputs import total_wrapper
from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from check_hazards_on_balanced_hall_permission_boxes import matches, pack_boxes
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from kleene_matching_on_partial_permissions import augmenting_matcher, possible_values
from located_permissions_in_matching_and_clique_circuits import (
    clique_block, clique_orbit_boxes, flagged_endpoints, installed_matching,
    matching_block, split_colours,
)


def clique_words(n, k):
    edges = tuple(combinations(range(n), 2))
    return [sum(1 << i for i,(a,b) in enumerate(edges) if a in word and b in word)
            for word in combinations(range(n), k)]


def completions(box):
    unknown = [i for i,x in enumerate(box) if x == 2]
    base = sum(1 << i for i,x in enumerate(box) if x == 1)
    masks = [base]
    for i in unknown:
        masks.extend([m | 1 << i for m in masks])
    return masks


def check_program(program, boxes, witnesses, flags=False):
    circuit, output = program
    boxes = iter(boxes)
    count = resolved = 0
    while batch := tuple(islice(boxes, 192)):
        annotated = [(*b, *(int(x == 2) for x in b)) for b in batch] if flags else batch
        data, universe = pack_boxes(annotated)
        actual = possible_values(circuit,data,universe)[output]
        for j,box in enumerate(batch):
            words = completions(box)
            seen = {any(w & ~x == 0 for w in witnesses) for x in words}
            assert (actual[0] >> j & 1, actual[1] >> j & 1) == (False in seen, True in seen)
            count += 1
            resolved += len(words)
    return count, resolved, len(circuit.gates)


def matching_checks():
    n = 3
    witnesses = matches(n)
    rectangle = {n*i+j for i in (0,2) for j in (1,0)}
    block = check_program(matching_block(n,(0,2),(1,0)), product(
        *(range(3 if i in rectangle else 2) for i in range(n*n))), witnesses)
    reach = []
    for d in range(n+1):
        installed = ((1,0),(2,2),(0,1))[:n-d]
        fixed = {n*i+j for i,j in installed}
        boxes = product(*((1,) if i in fixed else range(3) for i in range(n*n)))
        reach.append(check_program(installed_matching(n,installed),boxes,witnesses))
    flags = check_program(flagged_endpoints(augmenting_matcher(n)),
                          product(range(3),repeat=n*n),witnesses,True)
    # A reported full matching can be false when its edges are absent.
    circuit, out = installed_matching(n,((0,1),(1,2),(2,0)))
    assert circuit.evaluate([0]*(n*n),1)[out] == 1 and not any(w == 0 for w in witnesses)
    return block, reach, flags


def clique_program_checks():
    rng = Random(3033)
    n,k = 6,3
    circuit, out, _, _ = total_wrapper(n,k)
    witnesses = clique_words(n,k)
    active = (4,0,2,5)
    edges = tuple(combinations(range(n),2))
    program = clique_block(n,k,active,(circuit,out))
    local_boxes = []
    for _ in range(12):
        base = [rng.randrange(2) for _ in edges]
        sites = [i for i,(a,b) in enumerate(edges) if a in active and b in active]
        for filling in product(range(3),repeat=len(sites)):
            box = base[:]
            for i,x in zip(sites,filling):
                box[i] = x
            local_boxes.append(box)
    blocks = check_program(program,local_boxes,witnesses)
    general = (tuple(rng.randrange(3) for _ in edges) for _ in range(640))
    flags = check_program(flagged_endpoints((circuit,out)),general,witnesses,True)
    return blocks, flags


def colour_embeddings():
    classes = incidences = refined = tight = 0
    for c,n in ((2,7),(2,9),(3,8),(4,6)):
        for labels in product(range(c), repeat=n):
            parts = split_colours(labels,c)
            b = (n+c-1)//c
            assert len(parts) == 2*c-1 and all(len(p) == b for p in parts)
            assert sorted(v for p in parts for v in p) == list(range((2*c-1)*b))
            new = {v:i for i,p in enumerate(parts) for v in p}
            groups = len({new[v] for v in range(n)})
            refined += groups > len(set(labels))
            tight += groups == 2*c-1
            for a,b1 in combinations(range(n),2):
                assert labels[a] == labels[b1] or new[a] != new[b1]
                incidences += 1
            classes += 1
    assert refined and tight
    return classes, incidences, refined, tight


def orbit_checks():
    n = 14
    witnesses = clique_words(n,n//2)
    boxes = []
    for j in (1,2,3):
        first = (0,j)
        last = tuple(set(range(4))-set(first))
        board, calibration = clique_orbit_boxes(n,(first,last))
        boxes.append((board,False))
    boxes.append((calibration(),False))
    boxes.extend((calibration(s),True) for s in combinations(range(4),3))
    histogram = tuple(boxes[0][0].count(x) for x in (0,1,2))
    snapshots = 0
    for box, answer in boxes:
        assert tuple(box.count(x) for x in (0,1,2)) == histogram
        for x in completions(box):
            assert any(w & ~x == 0 for w in witnesses) == answer
            snapshots += 1
    return len(boxes), histogram, snapshots


def literal_clique_checks():
    z3 = shutil.which("z3")
    if not z3:
        raise RuntimeError("literal endpoint controls require z3")
    yes = no = printed = supplied = 0
    for n in (6,8):
        h = n//2
        join = set(range(4,4+h-3))
        core = set(range(4))
        host = PermissionHost(n,h)
        edges = [(a-1,b-1) for a,b in host.network.edges]
        for completed in (False,True):
            graph = [int((a in join and b in core | join) or (b in join and a in core | join)
                         or (a < 2 <= b < 4) or (completed and (a,b) == (0,1)))
                     for a,b in edges]
            assert any(all(graph[i] for i,(a,b) in enumerate(edges) if a in s and b in s)
                       for s in combinations(range(n),h)) == completed
            pins = list(host.printed_permissions(graph))
            sites = len(host.fields)+3*len(edges)
            rows = len(host.clauses)+len(pins)
            with tempfile.NamedTemporaryFile(mode="w",suffix=".cnf") as stream:
                stream.write(f"p cnf {sites} {rows}\n")
                stream.writelines(f"{a} {b} {c} 0\n" for a,b,c in chain(host.clauses,pins))
                stream.flush()
                ans = subprocess.run([z3,"-dimacs",stream.name],check=True,
                                     text=True,capture_output=True).stdout.splitlines()
            assert ans[0] == ("s SATISFIABLE" if completed else "s UNSATISFIABLE")
            if completed:
                bits = bytearray(sites+1)
                signs = [int(v) for line in ans[1:] if line.startswith("v ") for v in line[2:].split()]
                assert {abs(v) for v in signs if v} == set(range(1,sites+1))
                for v in signs:
                    if v:
                        bits[abs(v)] = int(v>0)
                assert old_loss(chain(host.clauses,pins),bits) == 0
                named = host.lift({v+1 for v in {0,1,2} | join})
                named.extend([0]*(3*len(edges)))
                assert old_loss(chain(host.clauses,pins),named) == 0
                yes += 1
                supplied += rows
            else:
                no += 1
            printed += rows
    return yes, no, printed, supplied


if __name__ == "__main__":
    print("matching block, installed deficits and flags (boxes, resolutions, gates)",matching_checks(),flush=True)
    print("clique block and exact flags (boxes, resolutions, gates)",clique_program_checks(),flush=True)
    print("colour words, edges, genuine splits and tight part counts",colour_embeddings(),flush=True)
    print("balanced and calibration boxes, common histogram, resolutions",orbit_checks(),flush=True)
    print("literal SAT/UNSAT, printed decisions and each kind of positive witness rows",literal_clique_checks())
