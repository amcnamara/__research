"""Compare the complete signed guard before and after splicing it into a SAT instance."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import product
from operator import or_
from random import Random

from balanced_cuts_of_the_native_matching_guard import emission_owners
from gap_hard_inputs_for_native_matching_guard_cuts import (
    NativeRecords, active_registers, components, energy, occupied_prefix_word,
    old_majority, pad_gap, printed_terms)
from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardInteractions


def corner_cores(yes):
    rows = []
    for start in (1,4):
        for j in range(8):
            corner = 1 if yes and j==0 else j
            rows.append(tuple((1-2*((corner>>i)&1))*(start+i) for i in range(3)))
    return tuple(rows)


def literal_loss(rows,word):
    return sum(all(((word>>(abs(v)-1))&1)==int(v<0) for v in row) for row in rows)


def wire_map(factors):
    packets = {tuple(v for v,_ in scope):p for p,scope in enumerate(factors.source.packets)}
    result = {}
    for name,leaves in factors.wires.items():
        group = factors.parent.copies[name]
        for a,b,z in zip(group,group[1:]+group[:1],leaves,strict=True):
            roles = (a-1,b-1,z-1)
            scope = tuple(sorted(roles))
            p = packets[scope]
            positions = tuple(scope.index(v) for v in roles)
            assert tuple(factors.source.packets[p][i][1] for i in positions)==(0,1,0)
            result[a-1] = (b-1,p,positions)
    return result


def embedding(layout,base,whole):
    old_names = len(layout.names)
    ng = layout.gadget_variables
    def site(v):
        if v<3*ng:
            return v+3*old_names
        return v-3*ng+3*layout.variables+15*layout.start
    base_wires = wire_map(base)
    inside_wires = wire_map(whole)
    before = {end:(p,roles) for end,p,roles in inside_wires.values()}
    packets = {tuple(v for v,_ in scope):p for p,scope in enumerate(whole.source.packets)}
    mapped = {}
    gaps = []
    for a,(b,p,roles) in base_wires.items():
        end,real,real_roles = inside_wires[site(a)]
        permutation = tuple(real_roles[roles.index(i)] for i in range(3))
        mapped[p] = (real,permutation)
        assert base.weights[p]==whole.weights[real]
        if end!=site(b):
            incoming,in_roles = before[site(b)]
            gaps.append((end,real,real_roles[1],incoming,in_roles[1],site(b),whole.weights[real]))
            assert whole.weights[incoming]==whole.weights[real]
    for p,scope in enumerate(base.source.packets):
        if p in mapped:
            continue
        translated = tuple((site(v),sign) for v,sign in scope)
        q = packets[tuple(v for v,_ in translated)]
        assert translated==whole.source.packets[q]
        mapped[p] = (q,(0,1,2))
    binary = {v:site(v) for v in base.source.shared}
    assert len({q for q,_ in mapped.values()})==len(mapped)==len(base.source.packets)
    assert {site(v) for v in base.clause_guards}==set(whole.clause_guards)&set(binary.values())
    assert sorted(g[-1] for g in gaps)==[1,1,8]
    return binary,mapped,gaps


def seam_controls(layout,whole,bags,seed):
    base = GuardInteractions(guarded_three_contact_source(layout.gadget,layout.gadget_variables))
    bits,packets,gaps = embedding(layout,base,whole)
    assert set(bits.values())|{whole.parent.width+p for p,_ in packets.values()}==set(bags.owner)
    mask = sum(1<<v for v in bits.values())
    all_bits = sum(1<<v for v in whole.source.shared)
    rng = Random(seed)
    tested = 0
    for _ in range(3):
        outside = rng.getrandbits(whole.parent.width)&all_bits&~mask
        exterior_choices = [rng.randrange(3) for _ in whole.source.packets]
        constant = None
        for _ in range(8):
            word = sum(rng.randrange(2)<<v for v in bits)
            choices = tuple(rng.randrange(3) for _ in base.source.packets)
            full_word = outside|sum(((word>>v)&1)<<u for v,u in bits.items())
            full_choices = exterior_choices.copy()
            for j,(target,permutation) in packets.items():
                full_choices[target] = permutation[choices[j]]
            difference = 0
            for end,p,i,pre,h,b,w in gaps:
                a = int(full_choices[p]!=i)
                first = (full_word>>end)&1
                last = int(full_choices[pre]!=h)
                d = (full_word>>b)&1
                difference += w*((a^first)+(last^d)-(a^d))
            value = energy(whole,full_word,full_choices)-energy(base,word,choices)-difference
            if constant is None:
                constant = value
            assert constant==value
            tested += 1
    return tested


def boundary_readings(bags,contacts):
    assert len({v for c in contacts for v in (c.binary,c.packet)})==12
    def sides(word,inside):
        state = {}
        for j,c in enumerate(contacts):
            value = word>>j&1
            if (c.binary in bags.owner)==inside:
                state[c.binary] = value
            else:
                state[c.packet] = c.position if value^c.sign else (c.position+1)%3
        return state
    for a,b in product(range(64),repeat=2):
        values = sides(a,True)|sides(b,False)
        cost = sum(c.weight*c.mismatch(values[c.binary],values[c.packet]) for c in contacts)
        assert cost==sum(c.weight for j,c in enumerate(contacts) if (a^b)>>j&1)
    assert sum(c.weight for c in contacts)==20
    return 64**2


def actual_image(yes):
    rows = corner_cores(yes)
    layout = pad_gap(rows,6)
    m = len(layout.base)*layout.copies
    assert (layout.side,m,len(layout.rows),layout.variables,layout.roots)==(2,1024,1154,32,(1,4))
    assert components(layout.rows,layout.variables)==(1,)
    assert all(len(set(map(abs,row)))==3 for row in layout.rows)
    assert 64*len(layout.rows)<=73*m
    losses = [literal_loss(layout.rows,layout.extend(word)) for word in range(64)]
    assert losses==[layout.copies*literal_loss(rows,word) for word in range(64)]
    assert min(losses)==(0 if yes else 128)
    factors = printed_terms(layout)
    records = NativeRecords(factors)
    sizes = len(records.shared),records.packets,records.ceiling,records.width
    assert sizes==(13912,19714,1620956,415018076)
    rng = Random(435+yes)
    for word in (0,1,29,63):
        binary,choices = active_registers(factors,layout.extend(word))
        assert old_majority(factors,binary,6)==word
        assert energy(factors,binary,choices)==losses[word]
        tern = list(choices)
        for site in rng.sample(records.shared,30):
            binary ^= 1<<site
        for p in rng.sample(range(records.packets),25):
            tern[p] = (tern[p]+1)%3
        assert energy(factors,binary,tern)>=layout.copies*layout.old_loss(old_majority(factors,binary,6))
    bags = layout.native_bags()
    law = bags.law
    assert len(bags.owner)==3832 and len(law.colors)==33626 and len(bags.edges)==4749
    assert bags.spectral_cut_bound(range(4))==Fraction(12,169)
    boundary = [c for (v,p),c in law.pairs.items() if (v in bags.owner)!=(p in bags.owner)]
    assert sorted(c.weight for c in boundary)==[1,1,1,1,8,8]
    patterns = boundary_readings(bags,boundary)
    contacts = set()
    for j,bank in enumerate(bags.banks[:4]):
        for i in range(4):
            h = layout.start+8*j+2*i
            a,b = (3*layout.variables+15*k+5 for k in (h,h+1))
            p, = (p for port,_,_,_,p in law.adjacency[a] if port==1)
            assert (b,p) in law.pairs and bank[bags.owner[p]]==bags.owner[b]
            contacts.add((b,p))
    assert len(contacts)==16
    def first_core(site):
        if site<3*layout.variables:
            return site<9
        return (site-3*layout.variables)//15 < 8*layout.copies
    left = {v for v,inside in emission_owners(law,first_core).items() if inside}
    assert len(left)==14863 and len(law.colors)<=3*len(left)<=2*len(law.colors)
    assert sum((v in left)!=(p in left) for v,p in law.pairs)==6
    for _ in range(10):
        cut = set(rng.sample(sorted(bags.owner),len(bags.owner)//2))
        crossings,pairs = bags.crossing_matching(cut)
        safe = [(v,p) for v,p in pairs if all(u in bags.owner for u in (*bags.adj[v],*bags.adj[p]))]
        assert 169*crossings>=12 and crossings<=18*len(pairs)
        assert len(safe)>=len(pairs)-6
    return sizes,seam_controls(layout,factors,bags,8789+yes),patterns


def all_small_hashes():
    cases = 0
    for mask in range(1,16):
        support = {x for x in range(4) if mask>>x&1}
        counts = Counter()
        for rows in product(range(4),repeat=3):
            for off in range(8):
                hashed = {x:off^sum(((x&r).bit_count()%2)<<j for j,r in enumerate(rows))
                          for x in support}
                def exists(rs,o,k,i):
                    assert rs==rows and o==off
                    return any((hashed[x]&((1<<k)-1))==0 and (i is None or x>>i&1) for x in support)
                counts[occupied_prefix_word(2,rows,off,exists,support.__contains__,min(support))]+=1
                cases += 1
        assert all(9*len(support)*counts[x]>=2*512 for x in support)
    support = {1,2}
    # Every prefix stays occupied with two words. Their bitwise union is invalid.
    assert occupied_prefix_word(2,(0,0,0),0,lambda *_:True,support.__contains__,1)==1
    return cases


def tag_buckets(rows,offset,powers):
    """Solve every prefix on three dyadic native fibers by affine elimination on each tag."""
    spaces = {i:(0,[1<<j for j in range(p)]) for i,p in enumerate(powers)}
    answers = []
    for k in range(len(rows)+1):
        words = [i|((point|reduce(or_,basis,0))<<2) for i,(point,basis) in spaces.items()]
        answers.append((bool(words),reduce(or_,words,0)))
        if k==len(rows):
            break
        r = rows[k]>>2
        for i,(point,basis) in list(spaces.items()):
            wrong = ((i&rows[k]).bit_count()+(point&r).bit_count()+(offset>>k))&1
            pivot = next((v for v in basis if (v&r).bit_count()%2),None)
            if pivot is None:
                if wrong:
                    del spaces[i]
            else:
                spaces[i] = (point^(pivot if wrong else 0),
                             [v^(pivot if (v&r).bit_count()%2 else 0) for v in basis if v!=pivot])
    return answers


def native_hash_fibers():
    f = GuardInteractions(guarded_three_contact_source(((1,-2,3),),3))
    records = NativeRecords(f)
    binary,choices = active_registers(f,0)
    costs = None
    for p in range(records.packets):
        energies = [energy(f,binary,choices[:p]+(j,)+choices[p+1:]) for j in range(3)]
        if len(set(energies))>1:
            costs = energies
            break
    assert costs is not None
    powers = [256*(max(costs)-e) for e in costs]
    for i,e in enumerate(costs):
        tern = choices[:p]+(i,)+choices[p+1:]
        maximum = (1<<(256*(records.ceiling-e)))-1
        assert records.accepts(records.pack(binary,tern,maximum))
        assert not records.accepts(records.pack(binary,tern)+(1<<(records.word_width+256*(records.ceiling-e))))
        assert records.unpack(records.pack(binary,tern,1))==(binary,tern)
    assert not records.accepts(3<<len(records.shared))
    width = 2+max(powers)
    rng = Random(74573)
    seen = set()
    for forced in (0,1,2,None,None,None):
        rows = tuple(rng.getrandbits(width) for _ in range(width+1))
        off = rng.getrandbits(width+1)
        if forced is not None:
            witness = forced | (rng.getrandbits(powers[forced])<<2)
            rows = tuple(1<<j for j in range(width))+(rng.getrandbits(width),)
            off = sum(((r&witness).bit_count()%2)<<k for k,r in enumerate(rows))
        answers = tag_buckets(rows,off,powers)
        def exists(rs,o,k,i):
            assert rs==rows and o==off
            return answers[k][0] if i is None else (answers[k][1]>>i)&1
        def valid(z):
            return z%4<3 and (z>>2).bit_length()<=powers[z%4]
        z = occupied_prefix_word(width,rows,off,exists,valid,0)
        assert valid(z)
        if forced is not None:
            assert z%4==forced
        seen.add(z%4)
    assert seen=={0,1,2}
    return costs,powers,width


if __name__=='__main__':
    for yes in (True,False):
        print("complete fixture, binary/ternary sites, weight ceiling, tagged width, splice and boundary checks",
              yes,actual_image(yes),flush=True)
    print("exhaustive affine hash and nonempty support combinations",all_small_hashes(),flush=True)
    print("fixed native exterior at beta 256, three costs, dyadic tag powers and width",
          native_hash_fibers(),flush=True)
