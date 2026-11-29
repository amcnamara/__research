"""Unlabeled four-lift error recovery, actual large-source decoding and ambiguous planted controls."""

from collections import Counter
from itertools import permutations, product
from math import gcd
from random import Random

from check_parity_scores_at_five_row_junctions import direct_loss, realize_source_word
from check_sat_loss_at_five_row_junctions import print_native
from check_signed_literal_votes_on_matching_error_sources import literal_loss
from cyclotomic_one_color_vote_sources import slope_classes
from matching_errors_in_four_lift_quartets import ReceivedFourLift, TwinDifferences
from odd_bases_on_signed_source_clauses import odd_equation
from signed_literal_votes_on_matching_error_sources import balanced_layer_corner


def local_controls():
    checked = 0
    for twist in (0,1):
        scopes = [(a,2+b,4+(a^b^twist)) for a,b in product(range(2),repeat=2)]
        for word in range(64):
            good = [sum(word>>i&1 for i in row)%2 for row in scopes]
            changes = sum((((word>>(2*i))^(word>>(2*i+1)))&1)<<i for i in range(3))
            for e in range(4):
                aligned = []
                for j,row in enumerate(scopes):
                    local = sum((i&1)<<t for t,i in enumerate(row))
                    aligned.append(good[j]^(j==e)^((local&changes).bit_count()%2))
                assert [j for j,b in enumerate(aligned) if b!=int(sum(aligned)>2)] == [e]
                checked += 1
    # Nontrivial root swaps and parity compression in the union-find.
    rng = Random(631)
    for size in (5,17,192):
        values = [rng.randrange(2) for _ in range(size)]
        graph = TwinDifferences(size)
        order = list(range(size))
        rng.shuffle(order)
        for a,b in zip(order,order[1:]):
            graph.relate(a,b,values[a]^values[b])
        for a,b in product(range(size),repeat=2):
            ar,x = graph.find(a)
            br,y = graph.find(b)
            assert ar==br and x^y==values[a]^values[b]
    return checked


def encoded_rows(base, switch, rng, error):
    rows = []
    locations = []
    for g,(key,twist) in enumerate(base):
        for j,(a,b) in enumerate(product(range(2),repeat=2)):
            slots = tuple(2*f+t for f,t in zip(key,(a,b,a^b^twist)))
            corrupt = error(g,j,slots)
            if corrupt:
                locations.append(len(rows))
            corner = rng.choice((3,5,6) if corrupt else (1,2,4,7))
            rows.append(tuple((-1 if ((switch>>v)^(corner>>i))&1 else 1)*(v+1)
                              for i,v in enumerate(slots)))
    return rows,tuple(locations)


def general_bases():
    rng = Random(7290)
    checked = full = 0
    # A Boolean-vector Latin square, then a non-Latin dense simple tripartite base.
    for side in (4,8):
        names = 6*side
        for flavor in (0,1):
            base = [((a,side+b,2*side+(a^b if not flavor else (a+3*b)%side)),
                     rng.randrange(2)) for a,b in product(range(side),repeat=2)
                    if not flavor or (a+2*b)%5]
            for chance in (0,1,3):
                used = set()
                def marker(group, rank, sites):
                    if chance and group%chance==0 and rank==(3*group)%4 and used.isdisjoint(sites):
                        used.update(sites)
                        return True
                    return False
                rows,errors = encoded_rows(base,rng.getrandbits(names),rng,marker)
                # The fully saturated base has indistinguishable entire same-shore adjacency
                # classes. Supplied pairs are an independent control for the grouping stage.
                labels = list(range(1,names+1))
                rng.shuffle(labels)
                perm = list(range(len(rows)))
                rng.shuffle(perm)
                scrambled = [tuple(rng.sample([labels[abs(v)-1]*(1 if v>0 else -1)
                                               for v in rows[i]],3)) for i in perm]
                pairs = [labels[i:i+2] for i in range(0,names,2)]
                solver = ReceivedFourLift(scrambled,pairs)
                found = solver.corrected_errors()
                assert {perm[i] for i in found} == set(errors)
                word,loss = solver.witness(found)
                packed = sum(v<<(i-1) for i,v in word.items())
                assert literal_loss(scrambled,packed) == loss <= len(errors)
                for decorated in (False,True):
                    full += realize_source_word(scrambled,packed,decorated)
                checked += len(rows)
    return checked,full


def ambiguous_leaves(copies):
    # A and the two clean backbone triples per leaf form a connected bounded-degree core.
    rows = []
    leaves = []
    for i in range(copies):
        a,b,c = i,copies+i,2*copies+i
        marker,port,other = 3*copies+i,4*copies+i,5*copies+i
        for kind,key in enumerate(((a,b,c),(a,marker,port),((i+1)%copies,marker,other))):
            local = []
            for j,(u,v) in enumerate(product(range(2),repeat=2)):
                sites = tuple(1+2*f+t for f,t in zip(key,(u,v,u^v)))
                if kind == 0:
                    clause = (-sites[0],*sites[1:]) if j==0 else sites
                else:
                    clause = tuple(-x for x in sites)
                rows.append(clause)
                local.append(clause)
            if kind == 0:
                leaves.append(local)
    solver = ReceivedFourLift(rows)
    try:
        solver.corrected_errors()
    except ValueError as exc:
        assert "crosses clean" in str(exc)
    else:
        raise AssertionError("the components fail to determine the bad leaf")
    # The two A bits and every connector bit are pinned to zero in this demonstration.
    allowed = []
    for i,leaf in enumerate(leaves):
        choices = {}
        free = [2*(f*copies+i)+b for f in (1,2) for b in (0,1)]
        for x in range(16):
            word = sum(((x>>j)&1)<<site for j,site in enumerate(free))
            errors = tuple(j for j,(a,b) in enumerate(map(odd_equation,leaf))
                           if (word&a).bit_count()%2!=b)
            if len(errors)==1 and literal_loss(leaf,word)==0:
                choices[errors[0]] = word
        assert set(choices) == set(range(4))
        allowed.append(choices)
    checked = 0
    for selected in product(range(4),repeat=copies):
        word = sum(options[p] for options,p in zip(allowed,selected))
        assert literal_loss(rows,word)==0
        dirty = [j for j,(a,b) in enumerate(map(odd_equation,rows))
                 if (word&a).bit_count()%2!=b]
        assert dirty == [12*i+d for i,d in enumerate(selected)]
        assert len({abs(v) for j in dirty for v in rows[j]}) == 3*copies
        checked += 1
    return checked


def native_scores(solver, answer, decorated):
    anchor,private = solver.native_extension(answer,decorated)
    assert anchor == max(answer)+1
    width = 13 if decorated else 10
    assert len(private) == width*solver.size
    local_anchor,last,blocks = print_native([(1,2,3)],decorated)
    assert last-local_anchor == width
    values = [answer[v] for v in solver.names]
    totals = Counter()
    for j in range(solver.size):
        a,b,c = solver.letters[3*j:3*j+3]
        truth = (values[a>>1]^(a&1),values[b>>1]^(b&1),values[c>>1]^(c&1))
        totals[truth,bytes(private[j*width:(j+1)*width])] += 1
    loss = 0
    for (truth,bits),count in totals.items():
        names = dict(enumerate((*truth,0,*bits),start=1))
        loss += count*direct_loss(blocks[0],names)
    return len(blocks[0])*sum(totals.values()),loss


def scrambled_slope(prime, arbitrary_corners):
    classes = slope_classes(prime)
    rng = Random(6612+prime)
    labels = list(range(1,6*prime+1))
    rng.shuffle(labels)
    # Scramble names, the order of all rows, and each row's literal order independently of
    # the quartet proof. Only the checker retains the plant and the old row coordinates.
    planted = [rng.randrange(2) for _ in labels]
    count = 4*prime*(prime-1)
    step = 2*prime+1
    while gcd(step,count)!=1:
        step += 1
    offset = rng.randrange(count)
    perms = list(permutations(range(3)))
    types = [[u for u in range(8) if u.bit_count()%2==p] for p in (0,1)]
    marked = (classes.index(0),classes.index(33))
    errors = []
    truth = Counter()

    def source():
        for received in range(count):
            index = (step*received+offset)%count
            d,rest = divmod(index,4*prime)
            delta = d+1
            flag = int(classes[delta]>=33)
            t,x = divmod(rest,prime)
            typ = types[flag][t]
            ids = [(2*j+((typ>>j)&1))*prime+(x+j*delta)%prime for j in range(3)]
            if typ==7*flag and delta==marked[flag]:
                errors.append(received)
                corner = (3,5,6)[rng.randrange(3) if arbitrary_corners else (typ+x)%3]
            elif arbitrary_corners:
                corner = (1,2,4,7)[rng.randrange(4)]
            else:
                corner = typ^balanced_layer_corner(flag,classes[delta]-33*flag)
            row = tuple(labels[i]*(-1 if planted[i]^((corner>>j)&1) else 1)
                        for j,i in enumerate(ids))
            perm = perms[rng.randrange(6)]
            truth[tuple((corner>>j)&1 for j in perm)] += 1
            yield tuple(row[j] for j in perm)
    solver = ReceivedFourLift(source())
    assert len(solver.fibers) == 3*prime
    found = solver.corrected_errors()
    assert list(found) == errors and len(errors) == 2*prime
    answer,loss = solver.witness(found)
    assert loss == 0
    # All corrected solutions on this source lie in the four global even-shore translates.
    diff = [{answer[labels[i]]^planted[i] for i in range(j*2*prime,(j+1)*2*prime)}
            for j in range(3)]
    assert all(len(bits)==1 for bits in diff) and sum(next(iter(bits)) for bits in diff)%2==0
    assert sum(truth.values())==count and truth[(0,0,0)]==0
    physical = 0
    for decorated in (False,True):
        total,physical_loss = native_scores(solver,answer,decorated)
        assert physical_loss == loss
        physical += total
    return count,len(found),loss,physical


if __name__ == "__main__":
    print("single-quartet corrections",local_controls(),flush=True)
    print("general four-lift clauses and original printed clauses",*general_bases(),flush=True)
    print("distinct matching explanations on one fixed signed source",ambiguous_leaves(5),flush=True)
    for prime,arbitrary in ((193,True),(577,False)):
        print("scrambled prime, raw rows, exact recovered errors, ordinary loss, native clauses",prime,
              *scrambled_slope(prime,arbitrary),flush=True)
