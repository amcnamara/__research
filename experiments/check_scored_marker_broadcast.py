"""Independent rational counts for broadcast geometry and the full fallback proposal."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, perm, prod
from random import Random

from alternating_heads_in_native_phases import AlternatingHeadCycle
from broadcasting_marker_orientations_on_the_native_cycle import MarkerBroadcastCycle
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from scored_marker_broadcast import ScoredMarkerBroadcast, success_probability


def distinct_probability(colors, marks):
    return F(perm(colors,marks),colors**marks) if colors >= marks else F(0)


def mask_geometry(k, spacing, colors, exhaustive_ids=False):
    """Sum candidate probabilities and k single-leader atoms directly on named sites."""
    program = MarkerBroadcastCycle(k,spacing)
    accepted = {}
    id_words = 0
    for mask in range(1,1 << k):
        leader = mask & -mask
        sites = [i for i in range(k) if mask >> i & 1]
        if exhaustive_ids:
            hits = 0
            for ids in product(range(colors),repeat=k):
                hits += program.successful(mask,leader,0,ids)
                id_words += 1
            accepted[mask] = F(hits, colors**k)
        else:
            allowed = program.successful(mask,leader,0,range(k))
            accepted[mask] = allowed*distinct_probability(colors,len(sites))
    # Candidate status at the leader is sampled independently and can take either value.
    multiplicities = Counter()
    for i in range(k):
        for candidates in range(1 << k):
            multiplicities[candidates | (1 << i)] += (spacing-1)**(k-candidates.bit_count())
    one_named_leader = F((k-1)**(k-1), k**k)
    mass = sum(accepted[mask]*count for mask,count in multiplicities.items())
    return one_named_leader*mass/spacing**k, k*(1 << k), id_words


def geometry_controls():
    masks = id_words = 0
    for k,spacing,colors,literal_ids in (
        (4,1,1,True), (4,2,2,True), (4,3,3,True), (4,4,4,True),
        (6,2,4,False), (6,6,64,False), (8,3,64,False), (12,12,256,False),
    ):
        result, checked, identifiers = mask_geometry(k,spacing,colors,literal_ids)
        assert success_probability(k,spacing,colors) == result
        masks += checked
        id_words += identifiers
    for k,spacing in ((4,1),(6,5),(8,3),(12,12)):
        colors = 1 << (2*(k-1).bit_length())
        ref,checked,_ = mask_geometry(k,spacing,colors)
        assert success_probability(k,spacing) == ref
        masks += checked

    # At twenty heads only a singleton or an adjacent pair has a gap above 18.
    program = MarkerBroadcastCycle(20,2)
    assert (program.window,program.hops) == (18,20)
    for i in range(20):
        for distance in range(1,20):
            marks = (1 << i) | (1 << ((i+distance)%20))
            actual = program.successful(marks,1 << i,0,range(20))
            assert actual == (2 <= distance <= 18)
    colors = 1 << len(program.identifier)
    weighted = sum((comb(19,m-1)-(1 if m == 1 else 2 if m == 2 else 0))
                   * distinct_probability(colors,m) for m in range(1,21))
    assert success_probability(20,2) == F(19,20)**19*weighted/2**19
    cap = MarkerBroadcastCycle(12,12)
    assert (cap.window,cap.hops) == (12,9)
    assert cap.successful((1 << 9)-1,1,0,range(12))
    assert not cap.successful((1 << 10)-1,1,0,range(12))
    return masks,id_words,20*19


def one_clause_histograms(decorated):
    # Fix the common anchor to zero. Enumerate every other named microscopic bit,
    # including the closing pad, to obtain the true fixed-source clause masses.
    anchor, bits, blocks = print_native([(1,2,3)],decorated)
    masks = literal_masks(blocks[0])
    hist = [Counter() for _ in range(8)]
    for word in range(1 << bits):
        if not word & (1 << (anchor-1)):
            hist[word & 7][loss(masks,word)] += 1
    return hist


def flag_controls():
    rng = Random(59051)
    checked = passed = 0
    for k,spacing,trials in ((4,2,64),(12,12,25),(20,2,25)):
        program = ScoredMarkerBroadcast(AlternatingHeadCycle(k,t=F(2,3)),spacing).program
        gates = tuple(program.gates())
        all_sites = (1 << k)-1
        cases = []
        for j in range(trials):
            candidates = rng.getrandbits(k)
            leaders = 1 << rng.randrange(k)
            if j % 7 == 0:
                leaders = 0
            elif j % 7 == 1:
                leaders |= (leaders >> 1) or (1 << (k-1))
            ids = [rng.randrange(max(2,k//2)) for _ in range(k)] if j%3 else list(range(k))
            differences = rng.getrandbits(k)
            cases.append((candidates,leaders,differences,ids))
        if k == 20:
            for dist in (1,2,18,19):
                cases.append((1 << dist,1,0,list(range(k))))
        if k == 12:
            for m in (9,10):
                cases.append(((1 << m)-1,1,3,list(range(k))))
        # A late collision, an ID repeated only off the marked set, and odd parity.
        for duplicate in (False,True):
            ids = [0]*k
            ids[1], ids[3] = 1, 1 if duplicate else 2
            cases.append((10,1,0,ids))
        cases.append((10,1,1,list(range(k))))
        for candidates,leaders,diffs,ids in cases:
            values = rng.getrandbits(k)
            state = program.evaluate(gates,program.initial(candidates,leaders,values,diffs,ids))
            marks = [i for i in range(k) if (candidates|leaders) >> i & 1]
            valid = (leaders.bit_count() == 1 and diffs.bit_count()%2 == 0
                     and len(marks) <= program.hops and len({ids[i] for i in marks}) == len(marks))
            if valid:
                gaps = [b-a for a,b in zip(marks, (*marks[1:],marks[0]+k))]
                valid = max(gaps) <= program.window
            report = values
            if valid:
                leader = leaders.bit_length()-1
                bit = (values >> leader) & 1
                report = 0
                for step in range(k):
                    site = (leader+step)%k
                    report |= bit << site
                    bit ^= (diffs >> site) & 1
                assert bit == (values >> leader) & 1
                passed += 1
            assert state["accept"] == (all_sites if valid else 0)
            assert state["report"] == report
            checked += 1
    return checked,passed,checked-passed


def native_controls():
    words = differences = atoms = 0
    rng = Random(7823)
    for decorated in (False,True):
        hist = one_clause_histograms(decorated)
        for t in (F(2,3), F(1,1 << 256)):
            k = 4
            target = AlternatingHeadCycle(k,decorated,t)
            model = ScoredMarkerBroadcast(target,2)
            program = model.program
            geom,_,_ = mask_geometry(k,2,1 << len(program.identifier))
            assert model.geometry == geom
            clause = [sum(count*t**v for v,count in bins.items()) for bins in hist]
            edge = {}
            for a,b in product(range(2),repeat=2):
                # Sum the original source pad shared by the four signed clauses.
                edge[a,b] = sum(prod(clause[(a^sign) | ((b^sign) << 1) | ((z^pad) << 2)]
                                      for sign,pad in product(range(2),repeat=2)) for z in (0,1))
            copies = (k-1).bit_length()
            odds = F(edge[0,0],edge[0,1])**copies
            assert edge[0,0] == edge[1,1] and edge[0,1] == edge[1,0]
            by_heads = {h: 2*prod(edge[h[i-1],h[i]]**copies for i in range(k))
                        for h in product(range(2),repeat=k)}
            joint = Counter()
            even = F(0)
            for d in product(range(2),repeat=k):
                if sum(d) % 2:
                    continue
                weight = odds**d.count(0)/(1+odds)**k
                even += weight
                for seed in (0,1):
                    h = [seed]
                    for change in d[:-1]:
                        h.append(h[-1]^change)
                    assert h[-1]^h[0] == d[-1]
                    joint[tuple(h)] += weight/2
                differences += 1
            assert model.share == geom*even
            total = sum(by_heads.values())
            mass = {}
            for heads,fiber in by_heads.items():
                assert joint[heads]/even == fiber/total
                mass[heads] = geom*joint[heads]+(1-geom*even)/2**k
                assert model.head_probability(heads) == mass[heads]
                words += 1
            assert sum(mass.values()) == 1
            _,_,blocks = print_native(target.clauses,decorated)
            for _ in range(4):
                full = model.draw(rng)
                heads = tuple(full[j+1] for j in range(k))
                raw_loss = sum(not any(full[abs(lit)] ^ (lit < 0) for lit in row)
                               for block in blocks for row in block)
                assert model.probability(full) == mass[heads]*t**raw_loss/by_heads[heads]
                atoms += 1
    return words,differences,atoms


def elected_controls():
    masks = identifiers = traces = heads = 0
    for k,spacing,colors in ((4,1,1),(4,2,3),(4,4,4),(6,3,64),(12,12,256),(20,2,1024)):
        base = MarkerBroadcastCycle(k,spacing)
        if k == 20:
            # One singleton per site and k adjacent two-mark sets miss the 18-window.
            counts = [0]+[comb(k,h)-(k if h in (1,2) else 0) for h in range(1,k+1)]
            total = sum(counts[h]*distinct_probability(colors,h) for h in range(1,k+1))
        else:
            total = F(0)
            for mask in range(1 << k):
                marked = [i for i in range(k) if mask >> i & 1]
                h = len(marked)
                masks += 1
                if not h or h > base.hops or max(b-a for a,b in zip(marked,(*marked[1:],marked[0]+k))) > base.window:
                    continue
                if k == 4:
                    count = sum(len({ids[i] for i in marked}) == h
                                for ids in product(range(colors),repeat=k))
                    identifiers += colors**k
                    survive = F(count,colors**k)
                else:
                    survive = distinct_probability(colors,h)
                total += (spacing-1)**(k-h)*survive
        assert success_probability(k,spacing,colors,elect=True) == total/spacing**k

    k = 4
    rng = Random(9558)
    for decorated in (False,True):
        target = AlternatingHeadCycle(k,decorated,F(1,2))
        model = ScoredMarkerBroadcast(target,2,elect=True)
        program = model.program
        gates = tuple(program.gates())
        colors = 1 << len(program.identifier)
        expected = sum(comb(k,h)*distinct_probability(colors,h) for h in range(1,k+1))/2**k
        even = sum(comb(k,j)*target.wall_odds**(k-j) for j in range(0,k+1,2))/(1+target.wall_odds)**k
        assert model.geometry == expected and model.share == expected*even
        mass = [model.head_probability(word) for word in product(range(2),repeat=k)]
        assert mass == [expected*even*target.head_probability(word)+(1-expected*even)/2**k
                        for word in product(range(2),repeat=k)] and sum(mass) == 1
        heads += len(mass)
        for mask in range(1 << k):
            marked = [i for i in range(k) if mask >> i & 1]
            for ids in ((3,2,1,0),(2,0,0,3),(0,2,2,3)):
                for diffs in (9,11):
                    valid = bool(marked) and len({ids[i] for i in marked}) == len(marked) and diffs.bit_count()%2 == 0
                    seeds = rng.getrandbits(k)
                    state = program.evaluate(gates,program.initial(mask,0,seeds,diffs,ids))
                    report = seeds
                    if valid:
                        leader = min(marked,key=ids.__getitem__)
                        report = 0
                        value = (seeds >> leader) & 1
                        for step in range(k):
                            i = (leader+step)%k
                            report |= value << i
                            value ^= (diffs >> i) & 1
                    assert state["accept"] == 15*valid and state["report"] == report
                    traces += 1
    return masks,identifiers,traces,heads


if __name__ == "__main__":
    print("Candidate/leader masks, literal ID words and seam pairs", geometry_controls())
    print("Replayed token flags, orientation reports and fair fallbacks", flag_controls())
    print("Normalized heads, even differences and complete literal atom scores", native_controls())
    print("Elected candidate masks, ID words, flags/reports and head masses", elected_controls())
    geometry = success_probability(1024, 11, elect=True)
    assert F(99584, 100000) < geometry < F(99585, 100000)
    # At either native strength an odd difference word needs an equal edge.
    # k times the wall odds is below k^(-249), here below 2^(-2000).
    assert 1/(geometry*(1-F(1, 1 << 2000))) < F(100419, 100000)
    print("Certified full moment at 1024 sites < 1.00419")
