"""Direct projective circuits, sharp connected edit certificates and actual physical completions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from affine_charts_of_measured_clifford_witness_circuits import measured_charts
from check_four_terminals_for_pinned_plane_matchings import prism_source
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms, solution_words
from dense_affine_conditioning import Chart
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from occupation_biases_of_gaussian_nae_words import phase
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from pairing_guards_by_private_right_flips import remainder, linear_basis
from recovering_repairable_sat_words_from_affine_outputs import bit_sites, cubic_occurrence_search
from regular_completions_on_half_clique_permissions import half_set_from_color


def ket_gate(state,denom,gate):
    name,site,*tail = gate
    bit = 1<<site
    out = [(0,0)]*len(state)
    for x,(a,b) in enumerate(state):
        if name == "H":
            y = x & ~bit
            c,d = out[y]
            out[y] = c+a,d+b
            sign = -1 if x & bit else 1
            c,d = out[y|bit]
            out[y|bit] = c+sign*a,d+sign*b
        elif name in ("S","Z"):
            out[x] = phase((a,b),(1 if name=="S" else 2)*int(bool(x&bit)))
        elif name == "X":
            out[x^bit] = a,b
        elif name == "CX":
            out[x^(int(bool(x&bit))<<tail[0])] = a,b
        else:
            raise ValueError(name)
    return out,denom*(2 if name=="H" else 1)


def projective(n,program,seen):
    start = [(0,0)]*(1<<n)
    start[0] = (1,0)
    histories = [(0,start,1)]
    for op in program:
        following = []
        for record,state,denom in histories:
            if op[0]=="read":
                _,site,dest = op
                for bit in (0,1):
                    sub = [(0,0)]*len(state)
                    for x,amp in enumerate(state):
                        if amp != (0,0) and x>>site & 1 == bit:
                            assert not (x>>dest)&1
                            sub[x|(bit<<dest)] = amp
                    if any(a or b for a,b in sub):
                        following.append((record|(bit<<dest),sub,denom))
                continue
            gates = (op,)
            if op[0] in ("if","PX","PZ"):
                _,mask,value,action = op
                gates = action if op[0]=="if" else ((op[0][1],action),)
                if (record&mask).bit_count()%2 != value:
                    gates = ()
            for gate in gates:
                state,denom = ket_gate(state,denom,gate)
            following.append((record,state,denom))
        histories = following
    law = Counter()
    for _,state,denom in histories:
        for x,(a,b) in enumerate(state):
            if a or b:
                y = sum(((x>>i)&1)<<j for j,i in enumerate(seen))
                law[y] += F(a*a+b*b,denom)
    assert sum(law.values())==1
    return law


def circuit_controls():
    rng = Random(303399)
    counts = Counter()
    for trial in range(160):
        n = 5+trial%3
        records = [n-2,n-1]
        data = list(range(n-2))
        program = [("H",i) for i in data]
        for step,dest in enumerate(records):
            for _ in range(5):
                i,j = rng.sample(data,2)
                program.append(rng.choice((("H",i),("S",i),("X",i),("CX",i,j))))
            program.append(("read",rng.choice(data),dest))
            mask = sum(1<<q for q in records[:step+1])
            program.append((rng.choice(("PX","PZ")),mask,rng.randrange(2),rng.choice(data)))
            if trial%3:
                i,j = rng.sample(data,2)
                program.append(("if",mask,rng.randrange(2),(("S",j),("H",i),("CX",i,j))))
        program.append(("H",rng.choice(data)))
        seen = rng.sample(range(n),1+trial%n)
        actual = projective(n,program,seen)
        calculated = Counter()
        components = measured_charts(n,program,seen)
        for weight,chart in components:
            support = chart.points()
            for x in support:
                calculated[x] += weight/len(support)
        assert calculated == actual
        counts["projective circuit laws"] += 1
        counts["measured output comparisons"] += 1<<len(seen)
        counts["nonempty claimed histories"] += len(components)
    counter = [("H",0),("read",0,2),("if",4,1,(("H",1),))]
    assert projective(3,counter,(0,1)) == {0:F(1,2),1:F(1,4),3:F(1,4)}
    return counts


def native_program(count,h,ell):
    rows = joined_prisms(count)
    source,engine = cubic_occurrence_search(rows)
    pair = [w for w in solution_words(prism_source(6)) if not w&1]
    raw = source.repeated(sum(pair[0]<<(6*i) for i in range(count)))
    changes = [source.repeated((pair[0]^pair[1])<<(6*i)) for i in range(count)]
    program = []
    for change in changes:
        control,*rest = [b.bit_length()-1 for b in bit_sites(change)]
        program.append(("H",control))
        program.extend(("CX",control,i) for i in rest)
    program.extend(("X",b.bit_length()-1) for b in bit_sites(raw))
    base = Chart(raw,tuple(changes))
    directions = list(changes)
    offset = raw
    assert h+ell <= count
    nraw = 3*len(rows)
    for cell in range(h+ell):
        seed = nraw+2*cell
        rec = seed+1
        program.extend((("H",seed),("read",seed,rec)))
        choices = [j for j in range(6*cell,6*cell+6) if all(v%6 != 0 for v in rows[j])]
        # Both sites are fair under the true logical bit. Their clauses use distinct positions.
        a,b = [(changes[cell] & (7<<(3*j))) for j in choices[:2]]
        a,b = a & -a,b & -b
        if cell < h:
            program.extend((("PX",1<<rec,0,a.bit_length()-1),("PX",1<<rec,1,b.bit_length()-1)))
            offset ^= a
            directions.append(a^b)
        else:
            program.append(("PX",1<<rec,1,a.bit_length()-1))
            directions.append(a)
    return rows,source,engine,base,Chart(offset,tuple(directions)),program,nraw+2*(h+ell)


def identical_charts(a,b):
    basis = linear_basis(b.directions)
    return (len(linear_basis(a.directions))==len(basis) and not remainder(a.offset^b.offset,basis)
            and all(not remainder(x,basis) for x in a.directions))


def connected_certificates():
    rng = Random(303400)
    counts = Counter()
    for count,h,ell in ((1,1,0),(2,1,1),(3,2,1),(5,1,2),(20,0,2)):
        rows,source,engine,clean,expected,program,n = native_program(count,h,ell)
        observed = tuple(range(3*len(rows)))
        ((weight,actual),) = measured_charts(n,program,observed)
        assert weight==1 and identical_charts(actual,expected)
        assert len(actual.directions)==count+h+ell
        for i in observed:
            def marginal(chart):
                return F(1,2) if any((d>>i)&1 for d in chart.directions) else (chart.offset>>i)&1
            assert marginal(actual)==marginal(clean)
        counts["gate-derived raw marginals"] += len(observed)
        rho = F(1,1<<ell)
        if count<=5:
            law = actual.points()
            violated = {x:tuple(j for j in range(len(rows)) if (x>>(3*j))&7 not in (1,2,4)) for x in law}
            eligible = {x for x,j in violated.items() if len(j)<=h}
            assert F(len(eligible),len(law))==rho
            candidates = clean.points()
            for x in law:
                best = min(sum(bool((x^y)&(7<<(3*j))) for j in range(len(rows))) for y in candidates)
                assert best==len(violated[x])
            counts["literal distances to the clean code"] += len(law)*len(candidates)
            if count<=3:
                location_max = constant_max = 0
                for cells in combinations(range(len(rows)),h):
                    allowed = [x for x in eligible if all(j in cells for j in violated[x])]
                    location_max = max(location_max,len(allowed))
                    for symbols in product((1,2,4),repeat=h):
                        locked = sum(7<<(3*j) for j in cells)
                        fixed = sum(s<<(3*j) for s,j in zip(symbols,cells))
                        hits = 0
                        for x in allowed:
                            y = (x&~locked)|fixed
                            hits += source.singleton(y) and source.unrepeat(y) is not None
                        constant_max = max(constant_max,hits)
                        counts["common replacement searches"] += 1
                assert location_max==len(law)>>(h+ell) and constant_max==len(law)>>(2*h+ell)
        cert,nodes,d = engine.minimum(actual,h,rho)
        assert cert and d==2*h+ell
        counts["minimum certificate nodes"] += nodes
        if count<=2:
            out = cert.apply(cert.chart.offset)
            x = source.unrepeat(out)
            assert x is not None and source.singleton(out)
            host = CubicOccurrenceCompletion(rows)
            chosen = {v for v in range(len(rows)) if x>>v&1}
            colors = host.lift(chosen,rng)
            assert host.decode(colors)==chosen
            factor,half = half_set_from_color(host.graph,colors)
            native,nrows,loss = packed_native_word(len(host.graph),half,factor)
            assert host.pins <= factor and native.sites>0 and loss==0
            counts["complete native words"] += 1
            counts["perfect numbered rows"] += nrows
    return counts


if __name__ == "__main__":
    for test in (circuit_controls,connected_certificates):
        print(test.__name__,dict(test()),flush=True)
