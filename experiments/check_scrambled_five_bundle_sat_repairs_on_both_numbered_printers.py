"""Scramble the actual exterior matches inside observed banks and score both microscopic SAT printers."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import native_sample
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_sat_loss_at_five_row_junctions import print_native
from cold_parity_prefixes_on_hidden_signed_ladders import complete_bundle_edges, native_bundle_preimage
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from ordinary_buffered_sat_fiber_from_received_row_errors import trellis_reference
from repairing_scrambled_signed_sat_banks_at_fixed_bundle_parities import ScrambledBankRepair
from shortened_currents_and_sampled_star_equations import native_opposite_word
from synthesizing_pauli_clause_updates import parity


def fixture(decorated, *, bipartite=False, corrupt=None, repeats=12):
    blocks = [list(range(30*v+1,30*v+31)) for v in range(8)]
    blocks[0][0],blocks[6][0] = blocks[6][0],blocks[0][0]
    edges = [(u,v,r) for u,v in combinations(range(5),2) if not bipartite or u<2<=v for r in range(repeats)]
    edges.extend(((0,5,0),(6,5,0),(6,7,0),(5,7,0)))
    stars = []
    for k,(u,v,r) in enumerate(edges):
        row = []
        for j in range(30):
            bank,lane = divmod(j,15)
            swap = int(not bipartite and r%4==2)
            other = 15*(bank^swap)+(lane+r)%15
            sign = int((lane+r)%15<7)
            delta = int(not bipartite and r>=3 and (r+bank)%4==0)
            a,b = blocks[u][j],blocks[v][other]
            if k==11 and corrupt=='split' and j in (0,15):
                a = blocks[u][15-j]
            if k==11 and corrupt=='sign' and j==0:
                delta ^= 1
            row.extend(((-1)**sign*a,(-1)**(sign^delta)*b))
        stars.append((k,tuple(row)))
    rows = [c for part in print_native(ordinary_rows(stars),decorated)[2] for c in part]
    Random(710038).shuffle(rows)
    return LastCellNativeWords(rows)


def local_bound():
    maximizers = []
    for a,b in product(range(16),repeat=2):
        mass = sum(min(x,y) for x,y in product((a,15-a),(b,15-b)))
        assert mass<=29
        if mass==29:
            maximizers.append((a,b))
    assert set(maximizers)==set(product((7,8),repeat=2))
    print("256 full bank-count pairs, four sharp conditional maximizers",maximizers,flush=True)


def sharp_local_prices():
    # Arbitrary rowwise pair reversals reduce to their two counts by permutation symmetry.
    half,full = (1<<15)-1,(1<<30)-1
    options = []
    for desired in (0,1):
        menu = []
        for x in (0,half,half<<15,full):
            if parity(x)==desired:
                menu.append((x,30))
            else:
                menu.extend((x^(1<<i),1) for i in range(30))
        assert sum(n for _,n in menu)==120
        options.append(menu)
    worst = [(-1,None),(-1,None)]
    for p,q in product(range(2),repeat=2):
        alignments = [(x&y,full^(x|y),n*m) for x,n in options[p] for y,m in options[q]]
        for a,b in product(range(16),repeat=2):
            s = (1<<a)-1 | (((1<<b)-1)<<15)
            mass = 0
            for ones,zeros,freq in alignments:
                mask = (ones & (full^s)) | (zeros & s)
                mass += freq*min((mask&half).bit_count(),(mask>>15).bit_count())
            if mass>worst[0][0]:
                worst[0] = mass,(p,q,a,b)
            if q==0:
                crossing = sum(n*min(((x^s)&half).bit_count(),((x^s)>>15).bit_count()) for x,n in options[p])
                if crossing>worst[1][0]:
                    worst[1] = crossing,(p,a,b)
    ff,fp = Fraction(worst[0][0],14400),Fraction(worst[1][0],120)
    assert ff==Fraction(2267,1200) and fp==Fraction(109,15)
    print("sharp two-free and one-free expectations on 1024+512 signed types",ff,worst[0][1],fp,worst[1][1],flush=True)
    return ff,fp


def replay_choice(solver,sample,answer):
    # Re-evaluate conditional minimization from each literal's actual physical site and sign.
    menus = solver.menus(sample)
    fixed = {v:next(iter(opts)) for v,opts in menus.items() if len(opts)==1}
    neighboring = defaultdict(list)
    for (u,v),(left,right) in solver.stars:
        def false(rows,w):
            return tuple(sum((1<<i) for i,(site,neg) in enumerate(bank) if bool((w>>site)&1) != neg)
                         for bank in (rows[:15],rows[15:]))
        f,g = ({s:false(rows,s) for s in opts} for rows,opts in ((left,menus[u]),(right,menus[v])))
        costs = {(x,y):min((a&b).bit_count() for a,b in zip(f[x],g[y],strict=True)) for x in f for y in g}
        neighboring[u].append((v,costs,False))
        neighboring[v].append((u,costs,True))
    for u,x,reported in answer.selected:
        values = {}
        for z in menus[u]:
            total = 0
            for v,table,reverse in neighboring[u]:
                other = {fixed[v]:120} if v in fixed else menus[v]
                total += sum(weight*(table[y,z] if reverse else table[z,y]) for y,weight in other.items())
            values[z] = total
        assert values[x]==reported==min(values.values())
        fixed[u] = x
    return len(answer.selected)


def all_four_color_sections(solver):
    """Check every one of the 4^5 sections against all parallel demands, before prescribing parities."""
    sites = sorted(solver.named.free)
    words = {v:[(solver.gauge&solver.blocks[v]) ^ (solver.first[v] if a else 0)
                ^ ((solver.blocks[v]^solver.first[v]) if b else 0) for a,b in product((0,1),repeat=2)] for v in sites}
    forbidden = set()
    for (u,v),(left,right) in solver.stars:
        if u not in words or v not in words:
            continue
        for i,j in product(range(4),repeat=2):
            opp = solver.false_mask(left,words[u][i]) ^ solver.false_mask(right,words[v][j])
            if (opp&32767)!=32767 and (opp>>15)!=32767:
                forbidden.add((sites.index(u),sites.index(v),i,j))
    return sum(all((colors[a],colors[b])!=(i,j) for a,b,i,j in forbidden) for colors in product(range(4),repeat=len(sites)))


def physical(decorated,bipartite=False,repeats=12):
    native = fixture(decorated,bipartite=bipartite,repeats=repeats)
    addresses = list(range(len(native.rows)))
    Random(622031).shuffle(addresses)
    solver = ScrambledBankRepair(native,addresses,1)
    names = {abs(v) for c in native.printed for v in c}
    adjacency = nx.Graph()
    for nodes,sides in solver.stars:
        if all(v in solver.named.free for v in nodes):
            adjacency.add_edges_from((a,b) for (a,_),(b,_) in zip(*sides,strict=True))
    component_sizes = sorted(map(len,nx.connected_components(adjacency)))
    assert component_sizes==([75,75] if bipartite else [150])
    four = all_four_color_sections(solver)
    assert (four>0)==bipartite
    old = native_opposite_word(native.checks)
    old_cost = None if old is None else old[0]
    bundles,edges = complete_bundle_edges(native.checks)
    pos = {v:i for i,v in enumerate(native.sites)}
    rows = []
    choices = 0
    for j in range(3):
        if j==0:
            cost,incoming = native.complete((1<<len(native.sites))-1)
        else:
            cost,incoming = native_sample(native,addresses,0,1,preparation(3,4,True)[0],Random(88237+j),reference=trellis_reference)
        sample = solver.named.canonical(incoming)
        try:
            solver.named.repair(incoming)
        except ValueError as e:
            assert 'one site from each free group' in str(e)
        else:
            raise AssertionError("the earlier lane section unexpectedly accepted")
        old_pre = native_bundle_preimage(native.checks,bundles,edges,[sum((sample>>pos[v])&1 for v in block)%2 for block in bundles])
        assert old_pre is None
        coherent = solver.exact_bank_section(sample)
        assert (coherent is not None)==bipartite
        if coherent is not None:
            assert not ((coherent^sample)&solver.named.fiber.pinned)
            assert all(not parity((coherent^sample)&block) for block in solver.blocks.values())
            exact_loss,exact_word = native.complete(coherent)
            assert literal_loss(native.printed,exact_word,names)==exact_loss
        answer = solver.repair(incoming)
        assert literal_loss(native.printed,incoming,names)==cost
        assert literal_loss(native.printed,answer.physical,names)==answer.loss
        assert 16*answer.loss < 45*len(native.rows) and solver.named.canonical(answer.physical)==answer.canonical
        assert not ((sample^answer.canonical)&solver.named.fiber.pinned)
        assert errors_at(solver.named.fiber.records,sample)==errors_at(solver.named.fiber.records,answer.canonical)
        assert answer.stars==((6 if bipartite else 10)*repeats,1,3)
        sharp = Fraction(2267,1200)*answer.stars[0]+Fraction(109,15)+45
        assert answer.expected<=sharp<answer.coarse
        if not bipartite:
            assert 16*sharp<45*len(native.rows)
            assert (16*answer.coarse < 45*len(native.rows)) == (repeats==12)
        if j==0:
            choices += replay_choice(solver,sample,answer)
        rows.append((cost,answer.loss,(answer.canonical^sample).bit_count(),str(answer.expected)))
    assert 16*rows[0][0]>=45*len(native.rows)
    print("bipartite, decorated, original pivots and microscopic clauses, free component sizes, old conserved score, checked greedy steps, (incoming, repaired, edits, exact initial expectation)",
          bipartite,decorated,len(native.rows),len(native.printed),component_sizes,old_cost,choices,rows,"all four-color sections",four,"sharp",sharp,flush=True)


def public_gauge_control(decorated):
    native = fixture(decorated,repeats=5)
    rng = Random(145670)
    exterior = sorted(abs(native.mapping[x]) for x in native.sites)
    assert exterior[0]==1
    images = exterior[1:].copy()
    rng.shuffle(images)
    rename = dict(zip(exterior,[1]+images,strict=True))
    flips = {x for x in exterior if rng.randrange(2)}
    def write_literal(x):
        sign = (x<0) ^ (abs(x) in flips)
        return (-1 if sign else 1)*rename.get(abs(x),abs(x))
    changed = [tuple(write_literal(x) for x in row) for row in native.printed]
    rng.shuffle(changed)
    other = LastCellNativeWords(changed)
    addresses = list(range(len(native.rows)))
    old = ScrambledBankRepair(native,addresses,1)
    new = ScrambledBankRepair(other,addresses,1)
    assert any(0<(new.gauge&part).bit_count()<15 for v in new.named.free for part in
               (new.first[v],new.blocks[v]^new.first[v]))
    loss,raw = native_sample(native,addresses,0,1,preparation(3,4,True)[0],Random(88239),reference=trellis_reference)
    transported = {rename.get(x,x):bit^(x in flips) for x,bit in raw.items()}
    first,last = old.repair(raw),new.repair(transported)
    assert first.expected==last.expected and first.coarse==last.coarse
    assert literal_loss(other.printed,transported,set(raw))==loss
    assert last.loss==literal_loss(other.printed,last.physical,set(raw)) and 16*last.loss<45*len(other.rows)
    assert new.exact_bank_section(new.named.canonical(transported)) is None
    print("received gauge, decorated, name permutations, site flips, incoming, both repaired losses, exact mean",
          decorated,sum(a!=b for a,b in rename.items()),len(flips),loss,first.loss,last.loss,first.expected,flush=True)


def corruptions(decorated):
    clean = fixture(decorated)
    addresses = tuple(range(len(clean.rows)))
    start,source = clean.complete((1<<len(clean.sites))-1)
    best = ScrambledBankRepair(clean,addresses,1).repair(source)
    for mode,message in (('split','partitions'),('sign','inconsistent')):
        broken = fixture(decorated,corrupt=mode)
        names = {abs(v) for row in broken.printed for v in row}
        try:
            ScrambledBankRepair(broken,addresses,1)
        except ValueError as e:
            assert message in str(e)
        else:
            raise AssertionError("accepted a corrupted calibration")
        # Hold the entire microscopic word fixed first, then grant only its exterior.
        unchanged = literal_loss(broken.printed,best.physical,names)
        same_loss,same_word = broken.complete(best.canonical)
        assert same_loss==literal_loss(broken.printed,same_word,names)
        for copied,k in enumerate(addresses,1):
            try:
                trial = ScrambledBankRepair(broken,addresses,1,calibrate_except=(k,))
            except ValueError:
                continue
            repaired = trial.repair(source)
            assert repaired.loss==literal_loss(broken.printed,repaired.physical,names)
            assert errors_at(trial.named.fiber.records,trial.named.canonical(source))==errors_at(trial.named.fiber.records,repaired.canonical)
            break
        else:
            raise AssertionError("the blind single omission refit found no calibration")
        assert 16*max(unchanged,same_loss,repaired.loss)<45*len(addresses)
        print("single corruption; layout, type, original baseline, unchanged full map, same exterior re-completed, blind omission attempts/address/cost",
              decorated,mode,best.loss,unchanged,same_loss,copied,k,repaired.loss,flush=True)


if __name__=='__main__':
    local_bound()
    sharp_local_prices()
    for decorated in (False,True):
        for bipartite in (False,True):
            physical(decorated,bipartite)
        physical(decorated,repeats=5)
        public_gauge_control(decorated)
        corruptions(decorated)
