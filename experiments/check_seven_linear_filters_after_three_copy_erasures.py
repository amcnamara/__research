"""Check the signed loss counting behind the seven filters and compare actual readouts."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from decoding_erased_three_and_five_label_sat_answers import decode_erased, omitted_rows, seven_form_word
from decoding_old_witnesses_from_short_odd_outer_lists import odd_list_from_worlds, parity_set
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters


def planes_and_candidates():
    tested = cross = 0
    points = sorted(a | (b << 3) for a,b in product(range(1,8), repeat=2))
    for a,b in combinations(points,2):
        if a^b not in points or (a^b)<b:
            continue
        # The third clause may admit zero. Run all its normalized assignments,
        # also allowing a distinct signed clause to fail at any of the eight corners.
        for x,z in product(range(8),repeat=2):
            labels = (a|(x<<6), b|(z<<6), (a^b)|((x^z)<<6))
            pairs = []
            for f in range(1,8):
                retained = [w for w in labels if (f & (w & 7)).bit_count()%2 == 0]
                assert len(retained) in (1,3)
                value = 0
                for w in retained:
                    value ^= w
                pairs.append(((value>>3)&7,(value>>6)&7,len(retained)))
            assert sum(count==3 for _,_,count in pairs)==1
            for wrong in range(8):
                if any(((w >> 6)&7)==wrong for w in labels):
                    continue
                bad_y = {f for f,(y,_,_) in enumerate(pairs) if y==0}
                bad_z = {f for f,(_,v,_) in enumerate(pairs) if v==wrong}
                assert all(i==j for i in bad_y for j in bad_z)
                cross += 1
            tested += 1
    return tested,cross


def rectangle_bound():
    checked = 0
    for n in (42, 63, 84, 125, 250):
        for raw in range(n//42+1):
            r = F(raw,n)
            for b0 in range(0, min(n, raw+6)+1):
                for d0 in range(0,min(n,raw+6)+1):
                    b,d = F(b0,n),F(d0,n)
                    count = b+d-b*d+42*max(r-b,0)*max(r-d,0)
                    assert count >= 42*r*r
                    checked += 1
    return checked


def actual_stronger_readout():
    # Each world satisfies the one positive immutable relation, while vectors differ per copy.
    # Repeated old rows make it possible to erase whole slices without changing literal truth.
    rng = Random(52981)
    old = [(1,2,3)]*6 + [(-1,-2,-3)]*3
    worlds = [{i+1:int(i!=k) for i in range(3)} for k in range(3)]
    bank = [(worlds[j],worlds[(j+1)%3],worlds[(j+2)%3]) for j in range(3)]
    full = {q:odd_list_from_worlds(old,bank,q) for q in product(range(len(old)),repeat=3)}
    outcomes = []
    for rate in (0,40,70,85,95):
        data = {q:s for q,s in full.items() if rng.randrange(100)>=rate}
        word = seven_form_word(old,data)
        assert not omitted_rows(old,word)
        outcomes.append((len(data),len(omitted_rows(old,word))))
    # Genuine incomplete UNSAT data; missing lists may omit every extension of a clause pair.
    rows = contradictory_source()
    model = SharedRightCharacters(rows)
    supports = []
    for row in rows:
        scope = tuple(sorted(map(abs,row)))
        supports.append(tuple(sum(((v>>scope.index(abs(lit)))&1)<<j for j,lit in enumerate(row))
                              for v in model.representations[scope]))
    data = {q:tuple(a|(b<<3)|(c<<6) for a,b,c in product(*(supports[r] for r in q)))
            for q in product(range(len(rows)),repeat=3) if sum(len(supports[r])>1 for r in q)<=1}
    word = seven_form_word(rows,data)
    l = len(omitted_rows(rows,word))
    assert l==1 and len(rows)**3-len(data)==43
    return outcomes,(len(data),l)


def read_cell_bank(clauses):
    """Find the three worlds and erasure group of each clause in the signed repeated-scope ring."""
    from collections import Counter
    key = lambda row:tuple(sorted(row, key=abs))
    frequency = Counter(key(row) for row in clauses)
    cores = sorted(row for row, n in frequency.items() if n == 4)
    if 5*len(cores) != len(clauses) or not cores:
        raise ValueError("expected four repeated clauses and one link per cell")
    gauge = {abs(v):int(v<0) for row in cores for v in row}
    if len(gauge) != 3*len(cores):
        raise ValueError("the repeated core scopes must be disjoint")
    complement = set()
    links = [key(row) for row in clauses if frequency[key(row)]==1]
    for row in links:
        changed = [abs(v) for v in row if gauge[abs(v)] != (v<0)]
        if len(changed) != 1:
            raise ValueError("expected a single reversed connector literal")
        complement.update(changed)
    bank = [dict(gauge) for _ in range(3)]
    core_group = {}
    private = {}
    for i, row in enumerate(cores):
        active = sorted(abs(v) for v in row if abs(v) not in complement)
        if len(active)!=2:
            raise ValueError("a repeated clause needs two private colored sites")
        a,b = active
        for h, (x,y) in enumerate(((1,0),(0,1),(1,1))):
            bank[h][a] ^= x
            bank[h][b] ^= y
        core_group[row] = i
        private[a] = private[b] = i
    groups = []
    for row in map(key,clauses):
        if row in core_group:
            groups.append(core_group[row])
        else:
            ids = {private[abs(v)] for v in row if abs(v) in private}
            if len(ids) != 1:
                raise ValueError("one remaining clause must contain the private pair of a cell")
            groups.append(ids.pop())
    if max(Counter(groups).values()) != 5 or any(omitted_rows(clauses,w) for w in bank):
        raise ValueError("the reconstructed groups or worlds fail the original clauses")
    return tuple(bank), groups


def noisy_dictator(clauses, word):
    loss, *counts = noisy_right_word(clauses, word)
    assert loss==0
    return tuple(counts)


def noisy_right_word(clauses, word, choose_question=None, choose_labels=None):
    """Score an actual shared character and the given left dictator on both numbered prints."""
    from check_sat_loss_at_five_row_junctions import print_native
    from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
    from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
    from odd_right_labels_for_conditioned_folded_sat_queries import folded_right_bit, project
    rng = Random(416271)
    names, values = {}, {}
    stars = []
    for star_index in range(32):
        outer = (tuple(rng.randrange(len(clauses)) for _ in range(3)) if choose_question is None
                 else choose_question(rng, star_index))
        rows = tuple(clauses[i] for i in outer)
        scopes = tuple(tuple(map(abs,row)) for row in rows)
        domain = sum(1<<z for z in range(512) if all(
            any((z >> (3*j+i)) & 1 == (v > 0) for i,v in enumerate(row)) for j,row in enumerate(rows)))
        point = sum(word[v] << (3*j+i) for j,scope in enumerate(scopes) for i,v in enumerate(scope))
        labels = (point,) if choose_labels is None else choose_labels(clauses, word, outer)
        assert all(domain >> y & 1 for y in labels)
        coords = tuple(rng.randrange(3) for _ in range(3))
        pi = [project(z,coords) for z in range(512)]
        f0 = rng.randrange(1,128)
        star, used = [], set()
        for sign, f in ((1,f0),(-1,255^f0)):
            enabled = domain & sum(1<<z for z in range(512) if (f>>pi[z])&1)
            for _ in range(15):
                while True:
                    g = rng.getrandbits(512)&domain
                    h = g^(domain^enabled)^(enabled&rng.getrandbits(512)&rng.getrandbits(512)&rng.getrandbits(512))
                    addresses = tuple(min(t,domain^t) for t in (g,h))
                    if addresses[0]!=addresses[1] and used.isdisjoint(addresses):
                        break
                used.update(addresses)
                pair = []
                for t, addr in zip((g,h),addresses):
                    name = names.setdefault((scopes,addr),len(names)+1)
                    bit = folded_right_bit(labels,domain,addr)
                    assert values.setdefault(name,bit)==bit
                    pair.append(name if t==addr else -name)
                star.append((sign,*pair))
        stars.append(((f0>>pi[point])&1,star))
    ordinary = []
    mark = total = 0
    for i,(bit,star) in enumerate(stars):
        for partner in (0,1):
            p = len(names)+2*i+partner+1
            values[p] = bit
            mult = (-1)**partner
            local = [(s*p,mult*a,mult*b) for s,a,b in star]
            requests = [(1+sum(v<0 for v in r)+values[abs(r[1])]+values[abs(r[2])])%2 for r in local]
            u,v = divmod(i%225,15)
            mark += requests[u]!=requests[15+v]
            total += sum(x!=y for x in requests[:15] for y in requests[15:])
            ordinary.extend(local)
    loss = literal_score(ordinary,values)
    printed = []
    for decorated in (False,True):
        _,_,blocks = print_native(ordinary,decorated)
        received,rename = transformed([r for b in blocks for r in b],rng)
        full = lift_named_word(ordinary,values,decorated)
        named = {abs(v):full[u] ^ (v<0) for u,v in rename.items()}
        assert literal_score(received,named)==loss
        printed.append(len(received))
    return loss,len(ordinary),mark,2*len(stars),total,450*len(stars),printed


def partial_acquisition():
    q = 7
    triples = [(3*i+1,3*i+2,3*i+3) for i in range(q)]
    rows = [row for row in triples for _ in range(4)]
    rows += [(-triple[2], *triples[(i+1)%q][:2]) for i,triple in enumerate(triples)]
    rng = Random(512917)
    shuffled = rows.copy()
    rng.shuffle(shuffled)
    bank, groups = read_cell_bank(shuffled)
    data = {}
    for R in product(range(len(shuffled)),repeat=3):
        a,b,c = (groups[i] for i in R)
        if (a+b)%q!=c:
            data[R] = odd_list_from_worlds(shuffled,[(w,)*3 for w in bank],R)
    base = decode_erased(shuffled,3,3,data)
    stronger = seven_form_word(shuffled,data)
    assert len(omitted_rows(shuffled,base))==4 and not omitted_rows(shuffled,stronger)
    return len(shuffled),len(data),len(shuffled)**3-len(data),noisy_dictator(shuffled,stronger)


if __name__ == "__main__":
    print("Three-atom planes and allowed simultaneously failed form pairs",planes_and_candidates())
    print("Exact row, column and off-diagonal rectangle charges",rectangle_bound())
    print("Actual seven-form words from incomplete tables",actual_stronger_readout())
    print("Clauses-only uniform erasures, recovered word, cyclic marks and named positive-noise rows",partial_acquisition())
