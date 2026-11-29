"""Check the marked finite-temperature transfer against raw and microscopic literal enumerations."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from check_scored_marker_broadcast import one_clause_histograms
from collinear_ports_in_projective_quartet_assemblies import (
    COLD, CollinearProjectivePrint, ConnectedTernaryChecks, MarkedLineTransfer, marked_line_census,
)
from projective_line_native_profiles import ProjectiveLines
from winding_at_signed_five_row_junctions import floor_log2


def wrong(checks, values):
    return sum(sum(values[v] for v in scope)%2 != b for scope,b in checks)


def direct_conditional_bins():
    g = ProjectiveLines(4)
    scopes = [sum(1 << (a-1) for a in line) for line in g.lines]
    raw = g.raw_rows()
    masks = literal_masks(raw)
    counts = [Counter() for _ in range(8)]
    rng = Random(101)
    exact_source_checks = 0
    for x in range(1<<g.points):
        e = sum((x & scope).bit_count()%2 for scope in scopes)
        counts[x&7][e] += 1
        if rng.randrange(16)==0:
            assert loss(masks,x) == e
            exact_source_checks += len(raw)
    orbit = marked_line_census(4)
    for ports, h in enumerate(counts):
        assert h == {e:4*k for e,k in orbit[ports.bit_count()%2]}
    return counts,exact_source_checks


def independent_physical_transfer(counts):
    results = []
    for dec in (False,True):
        literal = one_clause_histograms(dec)
        for t in (Q(1,2), COLD):
            part, first = [], []
            for j in range(4):
                hist = literal[(1<<j)-1]
                total = sum(count*t**e for e,count in hist.items())
                part.append(total)
                first.append(sum(e*count*t**e for e,count in hist.items())/total)
            good, bad = part[1]**3*part[3], part[0]*part[2]**3
            eg, eb = 3*first[1]+first[3], first[0]+3*first[2]
            actual = MarkedLineTransfer(4,dec,t)
            # Every raw atom in a bin has the exact same distributional first moment.
            for ports in (0,1):
                by_loss = counts[ports]
                terms = {e:count*good**(35-e)*bad**e for e,count in by_loss.items()}
                total = sum(terms.values())
                mean = sum(weight*((35-e)*eg+e*eb) for e,weight in terms.items())/total
                assert total == actual.fixed_anchor[ports] and mean == actual.mean[ports]
            if t == COLD:
                assert actual.ratio < Q(1,1 << 1600) and 6 < actual.mean[1]-actual.mean[0] < 8
                gap = actual.normalized_mean(Q(1,40))-actual.normalized_mean(Q(1,192)+Q(3,1600))
                assert gap > Q(1,1 << 15)
                results.append((dec,floor_log2(actual.ratio),float(gap)))
    return results


def connected_extension():
    rng = Random(117)
    sources = [(((1,1,1),1),((2,3,4),0)), (((1,2,3),0),((1,2,3),1)),
               (((1,2,1),1),((4,5,6),0),((7,8,9),1))]
    for _ in range(8):
        sources.append(tuple((tuple(rng.randrange(1,6) for _ in range(3)),rng.randrange(2))
                             for _ in range(rng.randrange(1,7))))
    local_minima = assignments = 0
    for source in sources:
        out = ConnectedTernaryChecks(source)
        produced = out.equations
        assert 3*len(source) <= len(produced) <= 19*len(source)
        assert len({tuple(sorted(scope)) for scope,_ in produced}) == len(produced)
        assert min(Counter(v for scope,_ in produced for v in scope).values()) >= 2
        reach = {next(iter(out.names))}
        for _ in range(len(produced)):
            for scope,_ in produced:
                if reach.intersection(scope):
                    reach.update(scope)
        assert reach == {v for scope,_ in produced for v in scope}
        for bits in product(range(2),repeat=len(out.names)):
            old = dict(zip(sorted(out.names),bits))
            values = out.extend(old)
            assert wrong(produced,values) == wrong(source,old)
            for i,((scope,bit),sites) in enumerate(zip(source,out.triangles)):
                options = [wrong(produced[3*i:3*i+3],old|dict(zip(sites,v)))
                           for v in product(range(2),repeat=3)]
                assert min(options) == ((sum(old[v] for v in scope)%2) != bit)
                local_minima += 1
            assignments += 1
    return assignments,local_minima


def complete_hard_print():
    source = (((1,2,3),0),((1,2,3),1))
    checks = ConnectedTernaryChecks(source)
    printed = CollinearProjectivePrint(checks.equations)
    assert len(checks.equations) == 6
    assert len({tuple(sorted(row,key=abs)) for row in printed.rows}) == len(printed.rows)
    ports = checks.extend({1:1,2:0,3:0})
    assert wrong(checks.equations,ports) == 1
    visits = 0
    for dec in (False,True):
        _,last,blocks = print_native(printed.rows,dec)
        for values in (ports,dict.fromkeys(ports,0)):
            full = printed.complete_at_ports(values,dec)
            expected = 7*wrong(checks.equations,values)
            assert direct_loss(printed.rows,full) == sum(direct_loss(b,full) for b in blocks) == expected
            assert len(full) == last and expected*32 < 3*len(printed.rows)
            visits += sum(map(len,blocks))
    return len(printed.rows),visits


def enumerate_joined_micro_mean():
    # Compare the mean derivative of the complete joined partition through the actual
    # one-clause histogram with the conditioned response. Two opposite copies share all ports.
    checks = (((1,2,3),0),((1,2,3),1))
    model = CollinearProjectivePrint(checks,3)
    g = model.geometry
    t = Q(1,3)
    verified = 0
    for dec in (False,True):
        transfer = MarkedLineTransfer(3,dec,t)
        hist = one_clause_histograms(dec)
        values = [sum(count*t**e for e,count in hist[(1<<j)-1].items()) for j in range(4)]
        means = [sum(e*count*t**e for e,count in hist[(1<<j)-1].items())/values[j] for j in range(4)]
        first, z = Q(0), Q(0)
        for word in range(1 << (2*g.points-3)):
            assignment = {i:(word>>(i-1))&1 for i in range(1,2*g.points-3+1)}
            counts = Counter(sum(assignment[abs(v)]^(v<0) for v in row) for row in model.rows)
            weight = 2*prod(values[j]**c for j,c in counts.items())
            z += weight
            first += weight*sum(c*means[j] for j,c in counts.items())
        assert z == 16*prod(transfer.fixed_anchor)
        assert first/z == sum(transfer.mean)
        verified += 1 << (2*g.points-3)
    return verified


if __name__ == "__main__":
    bins, checks = direct_conditional_bins()
    print("literal source clause tests and all 32768 marked line words",checks,flush=True)
    print("physical cold log-odds floors and normalized mean gaps",independent_physical_transfer(bins),flush=True)
    print("connected old assignments and exact local minimum comparisons",connected_extension(),flush=True)
    print("hard print source clauses and scored microscopic clauses",complete_hard_print(),flush=True)
    print("joined raw configurations in independent full partition/mean checks",enumerate_joined_micro_mean(),flush=True)
