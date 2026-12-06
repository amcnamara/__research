"""Check optimal and fixed-basis coordinate costs and the resulting complete signed SAT words."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_duplicate_fork_requests_on_numbered_sat import signed_print
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from check_signed_fork_cycles_on_numbered_sat import emit_comparison
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from forest_phase_characters import basis
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import numbered_request_pair
from minimum_normal_coordinates_on_signed_fork_rings import (
    binary_word_on_image, coordinate_solution, dependent_fork_numbered_pair,
    normal_dictionary, priced_fork_word, read_domains,
)
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from parity_frames_on_two_link_sat_sources import transported_parity_word
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_forbidden_flats_between_signed_fork_cycles import flat_fork_numbered_pair
from separating_mixed_services_on_numbered_sat import numbered_service_pair
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings
from source_affine_word_search import greedy_basis


def tetra_records(copies, side=0, repeat=1, last=1):
    if copies < 1 or repeat < 1 or side and (side < 4 or side % 2):
        raise ValueError("use positive counts and an even torus side of at least four")
    spare = 6*copies+1
    count = spare+side**2
    body = []

    def pad(a, b, hole):
        body.extend(literal_row((a,b,spare), hole | z << 2) for z in (0,1))

    for i in range(copies):
        planes = ((1,2,3), (1,4,5), (2,4,6), (3,5,6))
        for j, plane in enumerate(planes):
            a,b,c = (6*i+v for v in plane)
            if j<3:
                body.extend(literal_row((a,b,c), h) for h in (1,2,4,7))
            for _ in range(repeat):
                pad(a, b, 3 if j<3 else last)
                if j<3:
                    pad(b,c,1)
        if i:
            pad(6*(i-1)+1, 6*i+1, 3)
    if side:
        def at(i,j):
            return spare+1+(i%side)*side+(j%side)
        for i,j in product(range(side),repeat=2):
            pad(at(i,j),at(i,j+1),3)
            pad(at(i,j),at(i+1,j),0)
        pad(1, at(0,0), 3)
    return count, tuple(body)


def emit(folder, copies=1, last=1):
    encoded = guarded_request_rings(*tetra_records(copies,last=last))
    frames, measures, indices = triangle_inventory(encoded.rows, 291)
    raw = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False,True):
        rows = signed_print(raw,decorated)
        path = folder / f"dependent-{copies}-{last}-{'decorated' if decorated else 'bare'}.rows"
        with path.open("wb") as stream:
            for row in rows:
                stream.write(ROW.pack(*row))
        print("Emitted", path.name, measures, indices, len(rows), file_digest(path),flush=True)


def calibrated(folder, seed, last, repeats):
    def compare(counts):
        return {"fixed greedy": priced_fork_word(counts, 1, fixed_basis=True),
                "minimum": priced_fork_word(counts, 1)}

    encoded = guarded_request_rings(*tetra_records(1, last=last))
    emit_comparison(folder, encoded, compare, "minimum", "calibrated-dependent", seed, repeats,
                    donor_label="fixed greedy")


def receive(path, kind, copies):
    printed = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in printed for v in row}
    print("Received",path.name,file_digest(path),len(printed),len(names),flush=True)
    if kind == "geometry":
        def check(counts):
            source = BinaryLowSource(counts)
            form = fork_formula(source)
            _,_,equations,holes = read_domains(form)
            rank = len(greedy_basis(holes))
            assert len(normal_dictionary(holes, copies))-rank == copies
            assert len(normal_dictionary(holes, 2*copies,fixed_basis=True))-rank == 2*copies
            for fixed,cap in ((False,copies-1),(True,2*copies-1)):
                try:
                    normal_dictionary(holes,cap,fixed_basis=fixed)
                except ValueError:
                    pass
                else:
                    raise AssertionError("a suboptimal coordinate budget sufficed")
            print("Received old clauses, holes, rank, minimum/fixed excess",
                  len(counts),len(holes),rank,copies,2*copies,flush=True)
            return source.fit().word
        result = numbered_triangle_services(printed,check)
    else:
        readers = {"minimum": lambda:dependent_fork_numbered_pair(printed,4,copies),
                   "greedy":lambda:dependent_fork_numbered_pair(printed,4,copies,fixed_basis=True),
                   "greedy full":lambda:dependent_fork_numbered_pair(printed,4,2*copies,fixed_basis=True),
                   "independent":lambda:flat_fork_numbered_pair(printed,4),
                   "requests":lambda:numbered_request_pair(printed,4),
                   "parity":lambda:numbered_service_pair(printed,4,transported_parity_word)}
        result = readers[kind]()
    actual = tuple(native_score(printed,names,word) for word in result.words)
    assert actual == result.costs
    if kind in ("minimum","greedy full"):
        assert actual == (0,0)
    print("Words",kind,getattr(result,"method","signed triangles"),actual,flush=True)


def dictionary_tests():
    points=range(1,8)
    planes=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(points,2)})
    families=0
    for size in range(8):
        for given in combinations(planes,size):
            active=sorted({v for p in given for v in p})
            r=len(basis(active))
            # Also try unequal positive incidences, retaining all actual rays.
            for rows in (given, tuple(p for i,p in enumerate(given) for _ in range(1+(i%3)))):
                greedy=set(greedy_basis(rows))
                covers=[set(D) for k in range(r,len(active)+1) for D in combinations(active,k)
                        if all(len(set(p).intersection(D))>=2 for p in given)]
                d=min(map(len,covers))-r
                h=min(len(D)-r for D in covers if D>=greedy)
                assert d<=h<=3*d
                for fixed,limit in ((False,d),(True,h)):
                    found=normal_dictionary(rows,limit,fixed_basis=fixed)
                    assert len(found)==r+limit and all(len(set(p).intersection(found))>=2 for p in given)
                    if limit:
                        try:
                            normal_dictionary(rows,limit-1,fixed_basis=fixed)
                        except ValueError:
                            pass
                        else:
                            raise AssertionError("undersized cover accepted")
                families+=1
    print("Weighted normal arrangements and exhaustive optimum checks", families,flush=True)


def subspace_tests():
    rng=Random(18871)
    cases=0
    for dimension in range(1,7):
        for _ in range(256):
            axes=rng.sample(range(1,1<<dimension),min(rng.randint(1,8),(1<<dimension)-1))
            clauses=[tuple(rng.choice((-1,1))*rng.randint(1,len(axes)) for _ in range(2))
                     for _ in range(rng.randint(0,14))]
            answer=binary_word_on_image(axes,clauses)
            images={sum(((v & x).bit_count()%2)<<i for i,v in enumerate(axes))
                    for x in range(1<<dimension)}
            working={word for word in images if all(any((word>>(abs(v)-1)&1)==(v>0) for v in row)
                                                   for row in clauses)}
            assert (answer is None and not working) or answer in working
            cases+=1
    print("Affine image and signed implication closure comparisons",cases,flush=True)


def source_tests():
    for copies, side in ((1,0),(2,0),(1,4),(2,8)):
        n,body=tetra_records(copies,side)
        form=ForkFormula(tuple(range(1,n+1)),body)
        _,_,equations,holes=read_domains(form)
        rank=len(greedy_basis(holes))
        assert len(normal_dictionary(holes,copies))==rank+copies
        assert len(normal_dictionary(holes,2*copies,fixed_basis=True))==rank+2*copies
        assert coordinate_solution(equations,holes,normal_dictionary(holes,copies)) is not None
        counts=Counter(guarded_request_rings(n,body).rows)
        word=priced_fork_word(counts,copies)
        assert BinaryLowSource(counts).cost(word)==0
        print("Glues, torus side, actual old clauses and excesses",copies,side,len(counts),copies,2*copies,flush=True)


if __name__=="__main__":
    if len(sys.argv)>=3 and sys.argv[1]=="--emit":
        emit(Path(sys.argv[2]),*(int(x) for x in sys.argv[3:]))
    elif len(sys.argv)==6 and sys.argv[1]=="--calibrated":
        calibrated(Path(sys.argv[2]), *(int(x) for x in sys.argv[3:]))
    elif len(sys.argv)==5 and sys.argv[1]=="--receive":
        receive(Path(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
    else:
        dictionary_tests()
        subspace_tests()
        source_tests()
