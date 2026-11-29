"""Exercise affine legal answers and transfer through the shared anchor of both Pauli prints."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_girth_and_protected_parity_sums_on_pauli_sockets import mermin_cover, mask_list
from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms
from inferring_pauli_operators_from_signed_clause_parities import selected_literal_parities, verify
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint, native_pauli_extension
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from rounding_named_pauli_clause_measurements import symplectic
from check_sat_loss_at_five_row_junctions import print_native
from check_short_boundary_gram_classes import cut_profile, indices, inverse_cut
from short_parity_proofs_on_pauli_labelled_stars import target


def completion(clause, raw, anchor, anchor_bit, private_start, decorated):
    values = dict(zip(map(abs, clause), raw))
    values[anchor] = anchor_bit
    previous = anchor_bit
    cursor = private_start
    for lit in clause:
        truth = values[abs(lit)] ^ (lit < 0)
        after = previous ^ truth
        values.update({cursor+1:after, cursor+2:truth, cursor+3:1})
        cursor += 3
        if decorated:
            cursor += 1
            values[cursor] = previous ^ 1
        previous = after
    assert previous == anchor_bit ^ 1
    values[cursor+1] = 0
    return values


def answer_terms(rows, decorated, anchor_bit):
    """Four times every local indicator, as an affine polynomial in its source spins."""
    if decorated is None:
        anchor = max(abs(x) for row in rows for x in row)+1
        blocks = [[row] for row in rows]
    else:
        anchor, _, blocks = print_native(rows, decorated)
    answers = []
    literal = {}
    checked = 0
    for k, (row, block) in enumerate(zip(rows, blocks, strict=True)):
        events = [defaultdict(Counter) for _ in block]
        truth_tables = []
        for raw in product(range(2),repeat=3):
            if sum(raw) % 2 != target(row):
                continue
            vals = (dict(zip(map(abs,row),raw)) if decorated is None else
                    completion(row,raw,anchor,anchor_bit,anchor+k*(13 if decorated else 10),decorated))
            character = {1 << (abs(lit)-1):(-1)**bit for lit,bit in zip(row,raw)}
            character[0] = 1
            truth_tables.append((raw,vals))
            for j,native in enumerate(block):
                a = tuple(vals[abs(lit)] for lit in native)
                allowed_mask = 7 if decorated is None else mask_list(decorated)[j]
                parity = sum((a[q] ^ (x<0)) for q,x in enumerate(native) if allowed_mask >> q & 1)
                assert parity % 2 and any(bit ^ (lit < 0) for bit,lit in zip(a,native))
                events[j][a].update(character)
                if decorated is not None:
                    m = 7 if decorated else 5
                    middle = block[m]
                    first, second, third = vals[abs(middle[0])], vals[abs(middle[2])], vals[abs(middle[1])]
                    inferred = (first^anchor_bit, second^(row[1]<0), third^anchor_bit^1)
                    assert inferred == tuple(vals[abs(lit)]^(lit<0) for lit in row)
                checked += 1
        for native, group in zip(block,events,strict=True):
            entry = {a:{m:v for m,v in p.items() if v} for a,p in group.items()}
            for a,p in entry.items():
                for raw, vals in truth_tables:
                    names = sum(b << (abs(lit)-1) for b,lit in zip(raw,row))
                    recovered = sum(c*(-1)**((m&names).bit_count()%2) for m,c in p.items())
                    assert recovered == 4*int(a == tuple(vals[abs(v)] for v in native))
                literal[len(answers),a] = dict(zip(map(abs,native),a))
            assert combine(entry.values()) == {0:4}
            answers.append(entry)
    return answers, literal, checked


def combine(polys):
    total = Counter()
    for p in polys:
        total.update(p)
    return {m:v for m,v in total.items() if v}


def multiply(left,right):
    out = Counter()
    for m,c in left.items():
        for n,d in right.items():
            out[m^n] += c*d
    return {m:v for m,v in out.items() if v}


def moment_controls():
    rows, _ = mermin_cover(5)
    ends = defaultdict(list)
    for i,row in enumerate(rows):
        for lit in row:
            ends[abs(lit)].append(i)
    edges = [tuple(ends[k]) for k in sorted(ends)]
    assert all(len(e) == 2 for e in edges)
    prof = cut_profile(edges)
    assert all(2*prof[k] > k for k in range(1,18)) and 2*prof[18] < 18
    charge = sum(target(r) << i for i,r in enumerate(rows))
    entry = inverse_cut(edges,charge)
    monomials = indices(45,2)
    # Recover all signed Gram classes on the independent cycle-integrated moments.
    representative = {}
    phase = {}
    for x in monomials:
        if x not in representative:
            for y in monomials:
                val = entry(x^y)
                if val:
                    assert representative.get(y,x) == x
                    representative[y], phase[y] = x, val
    for x,y in product(monomials,repeat=2):
        assert entry(x^y) == (phase[x]*phase[y] if representative[x] == representative[y] else 0)

    def expect(p,m=0):
        return sum(c*entry(x^m) for x,c in p.items())
    rng = Random(14752)
    checks = Counter()
    for kind, anchor_bit in ((None,0),(False,0),(False,1),(True,0),(True,1)):
        readouts, literal, count = answer_terms(rows,kind,anchor_bit)
        checks['literal odd-corner answers'] += count
        by_site = defaultdict(list)
        for (r,a),v in literal.items():
            for site,bit in v.items():
                by_site[site].append((r,a,bit))
        pair_queries = []
        for occurrences in by_site.values():
            for _ in range(3):
                left, right = rng.choices(occurrences,k=2)
                r,a,v = left
                s,b,w = right
                if v != w:
                    p = multiply(readouts[r][a],readouts[s][b])
                    assert expect(p) == 0
                    # Exercise multipliers through the full degree-four cutoff.
                    for m in (0,*rng.sample(monomials[46:],8)):
                        assert expect(p,m) == 0
                        checks['localized site conflicts'] += 1
                pair_queries.append((r,a,s,b,v,w))
        for r in range(len(readouts)):
            for a,p in readouts[r].items():
                for b,q in readouts[r].items():
                    pq = multiply(p,q)
                    for m in (0,*rng.sample(monomials[46:],2)):
                        assert expect(pq,m) == (4*expect(p,m) if a == b else 0)
                        checks['localized projector identities'] += 1
        for _ in range(200):
            # Three independent coordinates may contain the same row or site.
            triple = rng.choices(pair_queries,k=3)
            numerator = 1
            for r,a,s,b,v,w in triple:
                factor = expect(multiply(readouts[r][a],readouts[s][b]))
                assert factor >= 0
                numerator *= factor
            if any(v != w for *_,v,w in triple):
                assert numerator == 0
            checks['three-copy reports'] += 1
        # The Gram norm of arbitrary signed combinations of length-two outcome words.
        for _ in range(12):
            polys = []
            for _ in range(7):
                r,s = rng.choices(range(len(readouts)),k=2)
                p,q = [rng.choice(list(readouts[y].values())) for y in (r,s)]
                sign = rng.choice((-1,1))
                polys.append({m:sign*c for m,c in multiply(p,q).items()})
            total = combine(polys)
            buckets = Counter()
            for m,c in total.items():
                buckets[representative[m]] += phase[m]*c
            assert expect(multiply(total,total)) == sum(a*a for a in buckets.values())
            checks['signed Gram norms'] += 1
    return len(monomials)**2, len(set(representative.values())), dict(checks)


def hidden_ports():
    """Read the old word from the received middle row, for all sign frames and both anchors."""
    rng = Random(3535)
    tests = 0
    for signs in product((1,-1),repeat=3):
        row = tuple(i*s for i,s in enumerate(signs,1))
        for decorated in (False,True):
            anchor,end,blocks = print_native([row],decorated)
            labels = list(range(1,end+1))
            rng.shuffle(labels)
            gauge = {v:(labels[v-1], rng.randrange(2)) for v in range(1,end+1)}
            for a, word in product(range(2),product(range(2),repeat=3)):
                if sum(word)%2 != target(row):
                    continue
                values = completion(row,word,anchor,a,anchor,decorated)
                received = {label:values[v]^flip for v,(label,flip) in gauge.items()}
                previous,following,literal = blocks[0][7 if decorated else 5]
                def lookup(v):
                    name,flip = gauge[abs(v)]
                    return received[name]^flip
                inferred = (lookup(previous)^lookup(anchor),
                            lookup(literal)^(literal<0),lookup(following)^lookup(anchor)^1)
                assert inferred == tuple(bit^(v<0) for bit,v in zip(word,row))
                tests += 1
    return tests


def full_star_controls():
    """Use one supported folded tuple, its complement and actual sign-stratified bijections."""
    rng = Random(40316)
    width = 35
    atoms = list(actual_atoms())
    missing, pivot = min((row[0],row[1]) for row in atoms)
    by_face = [[row[3:] for row in atoms if row[:3] == (missing,pivot,sigma)]
               for sigma in (0,1)]
    printer = FoldedStarPrint(width)
    direction = rng.randrange(1,4**width)
    address = []
    for slot in range(30):
        side = int(slot >= 15)
        left,right,twist,_ = rng.choice(by_face[side])
        flip = rng.randrange(2)
        left *= (-1)**flip
        right *= (-1)**(flip^twist)
        axis = rng.randrange(4**width)
        while symplectic(axis,direction,width):
            axis = rng.randrange(4**width)
        address.append((side,left,right,(2*slot,2*slot+1),axis,rng.randrange(2)))
    printer.star(1000+pivot,direction,1,address)
    ports = tuple(v for row in printer.clauses for v in row[1:])
    lift = SocketLift((ports,tuple(-v for v in ports)),8,2,by_sign=True,rng=rng)
    operators = {v:printer.operators[old] for old,cloud in lift.clouds.items() for v in cloud}
    offset = max(operators)+1
    rows = []
    for idx,(_,choices) in enumerate(lift.materialize()):
        source_p = abs(printer.clauses[0][0])
        operators[offset+idx] = printer.operators[source_p]
        for i in range(30):
            rows.append(((-1)**int(i>=15)*(offset+idx),*choices[2*i:2*i+2]))
    signed_uses = Counter(v for row in rows for v in row[1:])
    assert all(signed_uses[i] == signed_uses[-i] == 1 for i in range(1,offset))
    result = []
    for decorated in (False,True):
        native, table, masks = native_pauli_extension(rows,operators,width,decorated)
        assert tuple(masks) == mask_list(decorated)*len(rows)
        assert verify(native,selected_literal_parities(native,masks),width,table)
        cases = sum(answer_terms(rows,decorated,bit)[2] for bit in range(2))
        result.append((len(native),len(table),cases))
    return len(rows), result


def ambiguous_middle():
    cases = 0
    for signs in product((1,-1),repeat=3):
        row = tuple(i*s for i,s in enumerate(signs,1))
        for decorated in (False,True):
            anchor,_,blocks = print_native([row],decorated)
            mid = blocks[0][7 if decorated else 5]
            records = defaultdict(list)
            for a, raw in product(range(2),product(range(2),repeat=3)):
                if sum(raw)%2 == target(row):
                    vals = completion(row,raw,anchor,a,anchor,decorated)
                    records[tuple(vals[abs(v)] for v in mid)].append((a,raw))
            for (a,r),(b,s) in records.values():
                assert a != b and r[0] != s[0] and r[1] == s[1] and r[2] != s[2]
            cases += len(records)
    return cases


def unrestricted_native_middle_answers():
    """Read the middle row of every locally legal word, also allowing the free closing pad."""
    complete = passing = patch = joins = 0
    for decorated in (False,True):
        stride = 7 if decorated else 5
        outcomes = defaultdict(set)
        for signs in product((1,-1), repeat=3):
            clause = tuple(s*v for v,s in enumerate(signs,1))
            anchor, end, blocks = print_native([clause],decorated)
            block = blocks[0]
            equations = []
            for row, mask in zip(block,mask_list(decorated), strict=True):
                subset = [v for i,v in enumerate(row) if mask >> i & 1]
                equations.append((sum(1 << (abs(v)-1) for v in subset),target(subset)))
            def admissible(word, queries):
                return all((word & equations[j][0]).bit_count()%2 == equations[j][1]
                           for j in queries)
            def bit(word, literal):
                return word >> (abs(literal)-1) & 1
            def decode(word):
                previous, after, second = block[stride]
                c = bit(word,anchor)
                truths = bit(word,previous)^c, bit(word,second)^(second<0), bit(word,after)^c^1
                return tuple(x^(v<0) for x,v in zip(truths,clause))
            fibers = Counter()
            for word in range(1 << end):
                complete += 1
                if admissible(word,range(len(block))):
                    raw = tuple(bit(word,v) for v in clause)
                    assert decode(word) == raw and sum(raw)%2 == target(clause)
                    fibers[bit(word,anchor),raw] += 1
                    passing += 1
            assert len(fibers) == 8 and set(fibers.values()) == {2}
            for role,queries in enumerate(((stride,0), (stride,), (stride,2*stride,3*stride))):
                sites = {anchor} | {abs(v) for j in queries for v in block[j]}
                for bits in product(range(2),repeat=len(sites)):
                    word = sum(b << (v-1) for b,v in zip(bits,sorted(sites)))
                    if admissible(word,queries):
                        exposed = bit(word,clause[role])
                        inferred = decode(word)[role]
                        assert inferred == exposed
                        outcomes[signs,role].add((bit(word,anchor),exposed,inferred))
                        patch += 1
        for left,right in product(outcomes.values(), repeat=2):
            for ca,va,a in left:
                for cb,vb,b in right:
                    if ca == cb and va == vb:
                        assert a == b
                        joins += 1
    return complete, passing, patch, joins


if __name__ == '__main__':
    print("Full source Gram, signed classes and affine native word checks", moment_controls())
    print("Hidden middle-row readings on the two anchor branches", hidden_ports(), ambiguous_middle())
    print("All native words, legal completions, partial records and two-block joins",
          unrestricted_native_middle_answers())
    print("Supported 35-qubit ordinary rows and both signed-socket native extensions", full_star_controls())
