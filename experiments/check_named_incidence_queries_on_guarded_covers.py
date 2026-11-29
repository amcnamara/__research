"""Literal and exact query checks on randomly relabelled guarded matching covers."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial
from random import Random

from local_terms_on_guarded_matching_covers import MacroCover, cover_offsets, source_clauses
from named_incidence_queries_on_guarded_covers import (
    Incidences, IndexedGuard, PacketIncidences, exact_minimum, hidden_cover, opposite_cycle,
    read_old_word, transcript_probability, unplanted_detection, verify_opposition)
from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source, read_source
from rounding_partly_active_guarded_matchings import GuardInteractions


def collision_controls():
    comparisons = 0
    for s in (2,3,4,5):
        perms = list(permutations(range(s)))
        for d in range(1,s+1):
            hits = 0
            for p,q in product(perms,repeat=2):
                sites = set()
                u = 0
                for _ in range(d):
                    sites.add(u)
                    u = p[u]
                hits += len(sites) == d and any(q[v] in sites for v in sites)
            assert Fraction(hits,factorial(s)**2) == unplanted_detection(s,d)
            comparisons += len(perms)**2
    print(comparisons,"two-permutation controls, including 360/576 at four sheets")


def adaptive_transcript(maps):
    # Four steps return to the starting fiber; the final address and its direction use the answers.
    p,q,r,t = maps
    a = p.index(0)
    b = q[a]
    c = t.index(b)
    d = r[c]
    edges = [(0,0,a,0),(0,1,a,b),(1,1,c,b),(1,0,c,d)]
    if d == 0:
        v = (a+1)%len(p)
        edges.append((0,0,v,p[v]))
    else:
        u = (d+1)%len(q)
        edges.append((0,1,q.index(u),u))
    return tuple(edges)


def named_transcript_controls(s):
    perms = tuple(permutations(range(s)))
    no = Counter(adaptive_transcript(maps) for maps in product(perms,repeat=4))
    balanced = tuple(sum(1<<v for v in group) for group in combinations(range(s),s//2))

    @lru_cache(maxsize=None)
    def allowed(c,x,shift):
        return [p for p in perms if all((c>>t&1) ^ (x>>u&1) == shift for t,u in enumerate(p))]

    yes = Counter()
    for c0,c1,x,y in product(balanced,repeat=4):
        pools = [allowed(c,mask,cover_offsets(j,True)[i]) for j,c in enumerate((c0,c1))
                 for i,mask in enumerate((x,y))]
        yes.update(adaptive_transcript(maps) for maps in product(*pools))
    histories = set(yes)|set(no)
    for law,planted in ((yes,True),(no,False)):
        total = sum(law.values())
        assert all(transcript_probability(s,t,planted) == Fraction(law[t],total) for t in histories)
    assert any(t[3][-1] == 0 for t in no) and all(t[3][-1] != 0 for t in yes)
    return len(histories),sum(yes.values())+sum(no.values())


def loss(rows, word):
    return sum(not any((word>>(abs(v)-1)&1) == (v>0) for v in row) for row in rows)


def complete_pass_count(rows, s):
    patterns = Counter((*[abs(v)-1 for v in row],
                        sum((v < 0)<<i for i,v in enumerate(row))) for row in rows)
    cutoff = 3*len(rows)
    count = 0
    for word in range(1<<(3*s)):
        score = sum(n for (a,b,c,pat),n in patterns.items()
                    if (word>>a&1)+2*(word>>b&1)+4*(word>>c&1) == pat)
        count += 32*score < cutoff
    return count


def actual_compilers():
    s,repeats = 4,32
    raw_count = packet_count = pair_count = readbacks = literal_witness = 0
    for planted,opt in ((True,0),(False,102)):
        cover = hidden_cover(repeats,s,planted,Random(11))
        rows = source_clauses(cover)
        assert len(rows)==1024 and len(MacroCover(cover).ball((0,),None,old_only=True)) == 3*s+len(rows)
        best,minimizer = exact_minimum(cover)
        assert best == loss(rows,minimizer) == opt
        assert complete_pass_count(rows,s) == (514 if planted else 0)
        oracle = Incidences(cover)
        certificate = opposite_cycle(oracle,2)
        assert oracle.reads <= 12 and bool(certificate) == (not planted)
        if certificate:
            assert verify_opposition(rows,certificate)
        before = oracle.reads
        witness = read_old_word(oracle)
        assert oracle.reads-before == 2*len(rows)
        if planted:
            assert witness == 106 and loss(rows,witness) == 0
        else:
            assert witness is None
        adapter = IndexedGuard(oracle)
        parent = guarded_three_contact_source(rows,3*s)
        actual = read_source(parent.clauses,parent.width)
        for j,row in enumerate(parent.clauses):
            before = oracle.reads
            assert adapter.numbered_row(j) == row and oracle.reads-before <= 2
        raw_count += len(parent.clauses)
        for j,packet in enumerate(actual.packets):
            before = oracle.reads
            assert adapter.sorted_packet(j) == packet and oracle.reads-before <= 3
        packet_count += len(actual.packets)
        from_packets = PacketIncidences(s,len(cover),adapter.ordinal,actual.packets.__getitem__)
        for j,i,t,inv in product((0,1,3,4),range(3),range(s),(False,True)):
            before = from_packets.reads
            assert from_packets.read(j,i,t,inv) == oracle.read(j,i,t,inv)
            assert from_packets.reads-before <= 5
            readbacks += 1
        before = from_packets.reads
        assert opposite_cycle(from_packets,2) == certificate and from_packets.reads-before <= 60
        if planted:
            native_word = parent.lift(witness)
            assert loss(parent.clauses,native_word) == 0
            literal_witness += len(parent.clauses)
            factors = GuardInteractions(parent,actual)
            selected = []
            for packet in actual.packets:
                chosen, = (i for i,(v,sign) in enumerate(packet) if (native_word>>v&1)^sign)
                selected.append(chosen)
            assert all(native_word>>g&1 for g in factors.clause_guards)
            for v,p,i,sign,w in factors.interactions():
                assert (native_word>>v&1) == sign ^ int(selected[p]==i) and w > 0
                pair_count += 1
    print("connected 1024-clause optima 0/102; strict passing words among 4096:",514,0)
    print(raw_count,"numbered rows,",packet_count,"sorted signed packets,",readbacks,"inverse/forward reconstructions")
    print(literal_witness,"satisfied printed witness rows and",pair_count,"zero-cost literal contacts")


if __name__ == "__main__":
    collision_controls()
    totals = [named_transcript_controls(s) for s in (2,4)]
    print(sum(x for x,_ in totals),"named adaptive histories and",sum(y for _,y in totals),"literal generating tables")
    actual_compilers()
