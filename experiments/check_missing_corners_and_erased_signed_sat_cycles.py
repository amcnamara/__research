"""Check named potentials, literal cycle erasures, product inversion and sign errors."""

from collections import defaultdict
from random import Random

from check_original_sat_bits_in_repeated_bank_signatures import marked_records
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from reading_missing_corners_from_folded_sat_cycles import (
    corner_transform, missing_corners, read_missing_corners,
)
from recovering_original_clauses_from_repeated_query_evaluations import colored_scope_edges, marked_cycles


def unpack(word):
    while word:
        low = word & -word
        yield low.bit_length()-1
        word ^= low


def product_mask(width, missing):
    def allowed(z):
        return all((z>>(3*i)) % 8 != (missing>>(3*i)) % 8 for i in range(width))
    return sum(1<<z for z in range(8**width) if allowed(z))


def exact_overlaps():
    # Complete canonical cubes for three overlapping five-point domains.
    domains = [sum(1<<i for i in xs) for xs in ((0,1,2,3,4),(2,3,4,5,6),(0,1,4,5,6))]
    vertices = sorted({a for d in domains for a in range(1<<7) if a & ~d == 0 and a < a^d})
    gauge_cases = atom_cases = incident_cases = roots = 0
    for seed in range(8):
        rng = Random(331+seed)
        names = rng.sample(range(100,100+3*len(vertices)),len(vertices))
        raw_name = dict(zip(vertices,names))
        gauge = {a:rng.randrange(2) for a in vertices}
        marks = {}
        incident = defaultdict(set)
        for d in domains:
            top = d.bit_length()-1
            for a in vertices:
                if a & ~d or a >= a^d:
                    continue
                for z in unpack(d):
                    v = a ^ (1<<z)
                    b = min(v,v^d)
                    lit = (z!=top) ^ gauge[a] ^ gauge[b]
                    edge = (*sorted((raw_name[a],raw_name[b])),lit)
                    assert marks.setdefault(edge,z) == z
                    incident[a].add(z)
                    incident[b].add(z)
        colors,paths,cycles = marked_cycles(set(names),marks)
        assert colors==list(range(7))
        for a in vertices:
            contributing = [d for d in domains if not a & ~d and a < a^d]
            assert incident[a] == set().union(*(set(unpack(d)) for d in contributing))
            assert (len(incident[a])==5) == (len(contributing)==1)
            incident_cases += 1
        for c in range(128):
            valid = all((c&v).bit_count()%2==h for v,h in cycles)
            assert valid==all((c&d).bit_count()%2 for d in domains)
            atom_cases += 1
            if valid:
                differences = {((paths[raw_name[a]][0]&c).bit_count()%2)^paths[raw_name[a]][1]
                               ^gauge[a]^((c&a).bit_count()%2) for a in vertices}
                assert len(differences)==1
                roots += len(vertices)
        gauge_cases += len(marks)
    return gauge_cases,atom_cases,incident_cases,roots


def orthogonality():
    units = sign_checks = 0
    rng = Random(8065)
    for u in range(4):
        n = 8**u
        for s in range(n):
            d = product_mask(u,s)
            assert corner_transform(u,1<<s) == d
            assert corner_transform(u,d) == 1<<s
            assert d.bit_count()==7**u
            units += 1
        for _ in range(100):
            vector = rng.getrandbits(n)
            assert corner_transform(u,corner_transform(u,vector)) == vector
            sign_checks += 1
    return units,sign_checks


def subspaces(dim):
    spaces = {frozenset((0,))}
    for v in range(1,1<<dim):
        spaces |= {s | {a^v for a in s} for s in spaces}
    return spaces


def production():
    report = []
    def inspect(supplied,scope,axes,colors,cycles,raw_masks):
        actual = [a+8*b for a in (0,3) for b in (1,2)]
        target = set(actual)
        assert dict(read_missing_corners(supplied,2,{scope:axes}))[scope] == (target,4)
        assert missing_corners(2,colors,cycles,axes) == (target,4)
        (sites, _, marks), = colored_scope_edges(bank_scopes(supplied)[1])
        all_domains = {s:product_mask(2,s) for s in actual}
        included = erased = 0
        for subset in range(16):
            keep = {a for j,a in enumerate(actual) if subset>>j&1}
            saved_domains = {all_domains[a] for a in keep}
            remaining = {}
            for edge,c in marks.items():
                a,b,_ = edge
                difference = raw_masks[a]^raw_masks[b]
                ordinary = difference == 1<<axes[c]
                folded = difference^(1<<axes[c])
                if ordinary or folded in saved_domains:
                    remaining[edge] = c
                else:
                    assert folded in all_domains.values()
                    erased += 1
            new_colors,_,rows = marked_cycles(sites,remaining)
            assert missing_corners(2,new_colors,rows,axes) == (keep,len(keep))
            included += len(remaining)
        basis = [sum(1<<j for j,c in enumerate(colors) if (all_domains[s]>>axes[c])&1)
                 for s in actual]
        spaces = subspaces(4)
        assert len(spaces)==67
        for space in spaces:
            rows = []
            found = set()
            for vector in space:
                row = 0
                for j in unpack(vector):
                    row ^= basis[j]
                    found.add(actual[j])
                rows.append((row,row.bit_count()%2))
            result,rank = missing_corners(2,colors,rows,axes)
            assert result==found and len(space)==1<<rank and len(target-found)<=4-rank
        assert missing_corners(2,colors,[(basis[0]^basis[1]^basis[2]^basis[3],0)],axes)==(target,1)
        wrong_sign = dict(marks)
        edge = next(e for e in marks if (raw_masks[e[0]]^raw_masks[e[1]]).bit_count()==48)
        a,b,h = edge
        assert (a,b,1^h) not in wrong_sign
        wrong_sign[a,b,1^h] = wrong_sign.pop(edge)
        _,_,inconsistent = marked_cycles(sites,wrong_sign)
        assert any(rhs != row.bit_count()%2 for row,rhs in inconsistent)
        vector = basis[0]
        try:
            missing_corners(2,colors,[(vector,0)],axes)
        except ValueError:
            pass
        else:
            raise AssertionError("an altered cycle constant should fail the sign check")
        altered = vector^1
        contaminated,_ = missing_corners(2,colors,[(altered,altered.bit_count()%2)],axes)
        assert len(contaminated ^ {actual[0]})==49
        report.extend((len(marks),included,erased,len(spaces),len(contaminated-{actual[0]})))
    parent = marked_records(inspect)
    return parent,report


if __name__ == "__main__":
    print("Gauged tokens, coefficient laws, incident unions, reconstructed bits",exact_overlaps(),flush=True)
    print("Seven-product units and independent round trips",orthogonality(),flush=True)
    print("Literal parent and marked tokens, retained/erased tokens, subspaces, spurious domains",
          production(),flush=True)
