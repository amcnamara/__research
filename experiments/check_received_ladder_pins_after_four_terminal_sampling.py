"""Disjoint edges, direct logical-word joins and literal pinning in the two-ladder prism."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random
import sys

import networkx as nx

from check_boundary_first_sampling_on_measured_prism_ladders import (
    FourReference, NumberedCyclicSAT, observation, paired_parity,
)
from check_numbered_transposition_of_two_three_use_prism_contacts import Projection, complete
from check_signed_continuations_on_numbered_prism_ports import (
    COLD_CELL, checked_repeated_words, grid_weight, independent_set_print, minima,
    physical_pins, received_bundles, stream_digest, triangle_rich_cubic,
)


def fillings(edges, vertices, contacts):
    """Every subset of at most four edges, leaving holes only at distinct contacts."""
    for k in range(5):
        for selected in combinations(edges, k):
            covered = {v for e in selected for v in e}
            holes = set(vertices)-covered
            if len(covered) == 2*k and holes.issubset(contacts):
                yield sum(1 << i for i, v in enumerate(contacts) if v in holes), selected


def delta(t):
    return t[0]*t[15]-t[3]*t[12]+t[5]*t[10]-t[6]*t[9]


def physical_prediction():
    """Use the displayed abstract ladder, without the recovery code or a planar sum."""
    rail = [(a, a+1) for a in (0,1,2,4,5,6)]
    edges = rail+[(a,a+4) for a in range(4)]
    records = []
    for mask, chosen in fillings(edges, range(8), (0,3,7,4)):
        private = sum(e in chosen for e in ((0,1),(3,7),(5,6))) % 2
        records.append((mask, private, int((0,4) in chosen), int((2,6) in chosen)))
    assert len(records) == 15
    for y, z in product(range(2), repeat=2):
        signed = [Counter(), Counter()]
        for mask, private, label, pin in records:
            if private == y:
                signed[pin][mask] += (-1)**(label*z)
        assert delta([signed[0][j]+signed[1][j] for j in range(16)]) == 0
        assert [delta(t) for t in signed] == [-(-1)**y, (-1)**y]
        if y == z == 1:
            assert [t[0] for t in signed] == [1,-1]
    expected = defaultdict(Counter)
    for (s,y,a,f), (t,w,b,_) in product(records, repeat=2):
        if t == ((s << 1) % 16 + (s >> 3)):
            for d in range(2):
                phase = a ^ b ^ ((s >> 1) & 1) ^ d
                expected[y,w,d][phase, phase | f] += 9
    assert [sum(v.values()) for k,v in sorted(expected.items())] == [144,144,90,90,90,90,45,45]
    return expected


def ground(ref, equations):
    """Enumerate the 18 local twelve-bit words by joining equal half syndromes."""
    assert ref.spins.n == 12 and len(ref.ends) == 18
    def syndrome(word):
        return sum(((word & row).bit_count() % 2) << i for i,(row,_) in enumerate(equations))
    target = sum(rhs << i for i,(_,rhs) in enumerate(equations))
    answer = set()
    for old in (ref.spins.shore, ref.spins.shore ^ 4095):
        def half(start):
            table = [(0,0)]
            for j in range(start, start+9):
                a,b = ref.ends[j]
                words = [w << (12+12*j) for w in minima(old>>a & 1, old>>b & 1)]
                local = [(syndrome(w),w) for w in words]
                table = [(q ^ t, v | w) for q,v in table for t,w in local]
            assert len(table) == 19683
            return table
        left = defaultdict(list)
        for label, word in half(0):
            left[label].append(old | word)
        need = target ^ syndrome(old)
        for label, word in half(9):
            for prefix in left.get(need ^ label, ()):
                answer.add(prefix | word)
    assert {ref.spins.energy(w) for w in answer} == {-96}
    return answer


def exposed_pin(shore, site):
    """Identify the new reading using only the service entries and actual rail taps."""
    mask,rhs = site
    assert mask.bit_count() == 1
    j,bit = divmod(mask.bit_length()-1-12,12)
    table = shore.tables[j]
    vals = {key:{rhs ^ (w>>bit & 1) for w in words} for key,words in table.words.items()}
    if all(v == {1} for v in vals.values()):
        return None
    matches = []
    for ix,root in enumerate(table.roots):
        u,v,flip = shore.ports.taps[root]
        if all(val == {key[ix]^flip} for key,val in vals.items()):
            matches.append(tuple(sorted((u,v))))
    pin, = matches
    return pin


def pinned_counts(join, records, pin):
    """Omit the queried cell to form each exterior coefficient. Never divide by its weight."""
    i, = [i for i,c in enumerate(join.cells) if pin in c.inside]
    cell = join.cells[i]
    local = [[Counter(),Counter()] for _ in range(2)]
    for links,ways in records[i].items():
        mask = sum(1<<j for j,e in enumerate(cell.part.joints) if e in links)
        for chosen,label in ways:
            for z in range(2):
                local[int(pin in chosen)][z][mask] += (-1)**(z*label)
    a = [0,0]
    empty = [0,0]
    for z,original in enumerate(cell.twists):
        assert [abs(delta(piece[z])) for piece in local] == [1,1]
        for mask,amount in original.items():
            active = frozenset(e for j,e in enumerate(cell.part.joints) if mask>>j & 1)
            label = (sum(join.labels[e] for e in active)+join.target) % 2
            cofactor = sum((-1)**(z*(m ^ label)) for _,m in records[1-i][active])
            assert sum(piece[z][mask] for piece in local)==amount
            for b in range(2):
                term = cofactor*local[b][z][mask]
                a[b] += term
                if mask == 0:
                    empty[b] += term
    assert all(n%2 == 0 for n in (*a,*empty)) and sum(a)==2*join.count
    return tuple(n//2 for n in a),tuple(n//2 for n in empty),cell.twists[1][0]


def subset_check(shore, pin):
    """Inspect each received mask and label, including masks hidden by cancellation."""
    join = shore.join
    assert len(join.cells) == 2 and join.width == 1 and join.price == 2
    records = []
    for cell in join.cells:
        cells = defaultdict(list)
        for s, inside in fillings(cell.inside, cell.part.inside, cell.part.boundary):
            links = frozenset(e for j,e in enumerate(cell.part.joints) if s>>j & 1)
            if sum(cell.priv[e] for e in (*inside, *links)) % 2 == cell.wanted:
                cells[links].append((inside, sum(cell.shared[e] for e in inside) % 2))
        for s in (0,3,5,6,9,10,12,15):
            links = frozenset(e for j,e in enumerate(cell.part.joints) if s>>j & 1)
            for z in range(2):
                assert sum((-1)**(z*a) for _,a in cells[links]) == cell.twists[z][s]
        records.append(cells)
    wanted = set()
    for k in (0,2,4):
        for subset in combinations(join.mapping, k):
            active = frozenset(subset)
            states, need, local, suffix = join.conditional(active)
            assert need == (join.target ^ (sum(join.labels[e] for e in active) % 2))
            for j in range(2):
                counts = Counter(l for _,l in records[j][active])
                assert local[j] == [counts[0],counts[1]]
            joint = Counter()
            for (x,a),(y,b) in product(*(r[active] for r in records)):
                joint[a ^ b] += 1
                if a ^ b == need:
                    wanted.add(frozenset((*x,*y,*active)))
            assert suffix[0] == [joint[0],joint[1]]
            assert join.restricted(active, set(join.mapping)-active) == joint[need]
    assert len(wanted) == join.count
    return wanted, (None if pin is None else pinned_counts(join, records, pin))


def actual_draws(shore,site):
    """All real indices of the emitted joint restoration, including all local choices."""
    pin = exposed_pin(shore,site)
    remaining, counts = subset_check(shore,pin)
    answer = set()
    for index in range(shore.join.count):
        mate = shore.join.unrank(index)
        remaining.remove(frozenset((v,w) for v,w in mate.items() if v<w))
        values = shore.ports.values(mate)
        ways = [t.words[tuple(values[r] for r in t.roots)] for t in shore.tables]
        for assignment in product(*ways):
            spin = shore.old + sum(x << (12+12*j) for j,x in enumerate(assignment))
            assert spin not in answer
            answer.add(spin)
    assert not remaining and len(answer) == shore.mass()
    return answer,counts


def extra_rows(prism, case):
    color = nx.bipartite.color(prism)
    site = 12+12*6+(0 if color[list(prism.edges)[6][0]] else 5)+4
    return [paired_parity(case, (site,), b) for b in range(2)]


def reload(decorated):
    prism = nx.circular_ladder_graph(6)
    rich,_ = triangle_rich_cubic(prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=38070+decorated)
    pins = physical_pins(case,case.frame(0,Random(403)))
    obs,query = observation(prism,case,0)
    second,again = observation(prism,case,1)
    assert query == again and tuple(p for p,_ in second) == tuple(p for p,_ in obs)
    extra = extra_rows(prism,case)
    d, = [i for i in range(len(obs)) if obs[i] != second[i]]
    # The last two six-bundle components before the final seven-bundle check.
    i,j = d-180, d-90
    assert (len(obs),i,j,d) == (2159,1860,1950,2040)
    assert len({u for pair,_ in obs+extra[0] for u in pair}.union(query)) == 2*(2159+15)+2
    address = tuple(pair for pair,_ in extra[0])
    digest = stream_digest(case.native.printed)
    assert digest == ("db49aeda1e1e7c545140028d60695de9dab4fe1ebfe03a3eb8aeefa4d5403892"
                      if decorated else
                      "e9da41d550b557317b521515c0dc11f613c5ac73e07ae3cbcdd2ce183b7ac866")
    assert extra[0][0][1] == 1 and extra[1][0][1] == 0
    assert extra[0][1:] == extra[1][1:] and address == tuple(pair for pair,_ in extra[1])
    print("input",decorated,digest,query,address,extra[0][0][1],flush=True)
    assert query == ((555401,557546) if decorated else (468265,469062))
    return case.native.printed,pins,obs,query,extra,(i,j,d)


def consistent(word, system):
    return not system.inconsistent and all((word&m).bit_count()%2 == b for m,b in system.constraints)


def fix(raw, rows):
    """Keep the first name of each pair and set its partner deterministically."""
    new = raw.copy()
    for (u,v),b in rows:
        new[v] = raw[u] ^ b
    return new


def test(decorated):
    printed,pins,obs,query,extra,indices = reload(decorated)
    reader = NumberedCyclicSAT(printed)
    q = grid_weight(COLD_CELL)**487
    ref = reader.condition(reader.read_pins(pins),q)
    bundles = received_bundles(reader.native,ref)
    assert len(bundles) == 228 and q*(1<<177) < Fraction(1,1<<1000)
    assert len(printed) == (1111500 if decorated else 844740)
    expected = physical_prediction()
    full = []
    for key in sorted(expected):
        changes = {j for j,b in zip(indices,key,strict=True) if b}
        observed = tuple((pair, val ^ int(i in changes)) for i,(pair,val) in enumerate(obs))
        base = Projection(bundles,observed)
        assert (len(base.constraints),base.dimension)==(51,4504)
        raw_words = ground(ref,base.constraints)
        model = FourReference(reader,pins,observed,weight=q,limit=2)
        assert len(model.shores)==2
        site, = Projection(bundles,extra[0]).constraints
        outcomes,cofactors = zip(*(actual_draws(s,site) for s in model.shores))
        (counts,empty,twist), = [e for e in cofactors if e is not None]
        assert cofactors.count(None)==1
        assert all(9*counts[b]==expected[key][0,b] for b in range(2))
        if key[:2] == (1,0):
            assert twist == 0 and empty == ((1,2) if not key[2] else (2,1))
            print("empty boundary after cancellation",key,counts,empty,flush=True)
        assert outcomes[0].isdisjoint(outcomes[1]) and set.union(*outcomes) == raw_words
        assert model.g == len(raw_words) and model.fiber.logical_count == (1<<177)
        taps = {pair:Projection(bundles,observed,tuple(zip(query,pair,strict=True)))
                for pair in product(range(2),repeat=2)}
        assert {p.dimension for p in taps.values()} == {4503}
        observed_hist = Counter()
        rejected = []
        for bit,rows in enumerate(extra):
            pinned = Projection(bundles,observed+rows)
            assert (len(pinned.constraints),pinned.dimension)==(52,4490)
            section = {v for v in raw_words if consistent(v,pinned)}
            assert section == ground(ref,pinned.constraints)
            for v in section:
                pairs = [p for p,m in taps.items() if consistent(v,m)]
                assert len(pairs)==2 and pairs[1]==tuple(1-x for x in pairs[0])
                phase = pairs[0][0] ^ pairs[0][1]
                observed_hist[phase,bit] += 1
            if key[:2] == (0,0):
                try:
                    FourReference(reader,pins,observed+rows,weight=q,limit=4)
                except ValueError as exc:
                    assert str(exc) == "expected a nonempty cubic graph"
                    rejected.append(str(exc))
                else:
                    raise AssertionError("reader unexpectedly accepted newly pinned input")
            if key in ((0,0,0),(1,0,0)):
                # Use an active-phase word. Verify the deterministic repair from a
                # random original lift, without choosing any private clause bits.
                spin = min(v for v in section if consistent(v,taps[0,0]))
                exterior = model.fiber.lift(spin,Random(12475+bit))
                raw = {abs(reader.native.mapping[u]): (exterior>>k & 1)^1^int(reader.native.mapping[u]<0)
                       for k,u in enumerate(reader.native.sites)}
                assert raw.items() >= pins.items()
                edited = fix(raw,rows)
                failed = sum(raw[u]^raw[v]^b for (u,v),b in rows)
                assert failed>0 and failed%2==0 and sum(raw[u]!=edited[u] for u in raw)==failed
                assert all((sum(edited[u] for u in names)+t)%2 == (spin>>j & 1)
                           for j,(names,t) in enumerate(bundles))
                full.append(complete(reader,edited,observed+rows,query,0))
        print("logical",key,dict(sorted(observed_hist.items())),rejected,flush=True)
        assert observed_hist == expected[key]
    for i in (0,2):
        result = checked_repeated_words(reader.native,reader.fibers.pinned,487,full[i:i+2])
        print("registered",i,result,flush=True)
        costs = ((1099594,1086445),(1097646,1083036)) if decorated else (
            (1128762,1047920),(1130710,1052303))
        assert result[0]==389310 and result[2]==(291982500 if decorated else 221906700)
        assert result[-1]==costs[i//2]


if __name__ == "__main__":
    layout, = sys.argv[1:]
    assert layout in ("bare","decorated")
    test(layout=="decorated")
