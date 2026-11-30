"""Enumerate raw signed marks and check every literal in back-substituted native words."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from eliminating_signed_quartets_on_a_numbered_sat_quotient import (
    RepeatedFrameWord, certify_quartet_minimum, eliminate_quartets, minimum_degree_order,
    numbered_order_words, opposite_positive_pairs,
)
from connected_five_clause_folded_sat_fixture import marked_counts, numbered_rows, path_inventory
from weak_starts_from_the_signed_pivot_pair_quotient import (
    received_pivot_quotient, score_native_orientations, signed_type_counts,
)


def raw_quartet_loss(records, word):
    return sum(weight for sites,b,weight in records if sum(word[v] for v in sites) % 2 != b)


def enumerate_orders():
    rng = Random(87084)
    stats = Counter()
    for n in range(4,12):
        for sample in range(8):
            names = rng.sample(range(50,500),n)
            choices = list(combinations(names,4))
            scopes = rng.sample(choices,min(n+4,len(choices)))
            sites = {v:[(rng.randrange(2), 2*v+j*1000) for j in (0,1)] for v in names}
            coordinates = {p:(v,g) for v,pairs in sites.items() for g,p in pairs}
            records = []
            for i,scope in enumerate(scopes):
                for b in (0,1):
                    physical = [rng.choice(sites[v]) for v in scope]
                    weight = (2+i) if i % 3 == 0 else rng.randrange(1,19)
                    if sample == 7:
                        weight *= 2**65 + 13
                    records.append((tuple(p for _,p in physical),
                                    b ^ (sum(g for g,_ in physical) % 2),weight))
            counts = signed_type_counts(coordinates,records)
            values = []
            for values_on_names in product((0,1),repeat=n):
                word = dict(zip(names,values_on_names))
                physical = {p:word[v]^g for p,(v,g) in coordinates.items()}
                values.append(raw_quartet_loss(records,physical))
                stats["complete raw signed energies"] += 1
            # Do not sort the second spelling. The optimizer must merge both orders.
            split = {}
            for scope, targets in counts.items():
                split[scope], split[scope[::-1]] = {0:targets[0]}, {1:targets[1]}
            floor = sum(min(c.values()) for c in counts.values())
            for order in (names, names[::-1], rng.sample(names,n)):
                answer = eliminate_quartets(split,order,n)
                lifted = {p:answer.word[v]^g for p,(v,g) in coordinates.items()}
                assert answer.loss == min(values) == raw_quartet_loss(records,lifted)
                assert answer.unavoidable == floor
                assert answer.stored_choices <= n*2**answer.width
                stats["backtracked order optima"] += 1
                if answer.width:
                    try:
                        eliminate_quartets(split,order,answer.width-1)
                    except ValueError as error:
                        assert "separator" in str(error)
                    else:
                        raise AssertionError("under-width order accepted")
                    stats["strict width rejections"] += 1
    return stats


def score_every_clause(printed, word):
    """Evaluate signed literals using the original numbering, including private variables."""
    assert all(value in (0,1) for value in word.values())
    names = {abs(v) for clause in printed for v in clause}
    assert set(word) == names
    return sum(not any(word[abs(v)] == int(v > 0) for v in clause) for clause in printed)


def check_marked_rows(rows, exterior):
    """Read the cyclic positive/negative literal pair directly, without the measured masks."""
    stars = defaultdict(list)
    for p, a, b in rows:
        stars[abs(p)].append((p,a,b))
    wrong = 0
    costs = [0,0]
    for j, star in enumerate(stars.values()):
        banks = [[row[1:] for row in star if int(row[0] < 0) == side] for side in (0,1)]
        assert len(banks[0]) == len(banks[1]) == 15
        left, right = divmod(j % 225,15)
        truths = [exterior[abs(v)] ^ int(v < 0) for pair in (banks[0][left],banks[1][right])
                  for v in pair]
        wrong += sum(truths) % 2 == 0
        for flip in (0,1):
            unpaid = [sum(all((exterior[abs(v)] ^ int(v < 0) ^ flip) == 0 for v in pair)
                          for pair in bank) for bank in banks]
            costs[flip] += min(unpaid)
    return wrong,tuple(costs)


def literal_numbered_controls():
    copies = 4
    canonical = path_inventory(2,3,opposed=True)
    blind = path_inventory(2,3,seed=7411,opposed=True)
    translation = {}
    for (f,_), (g,_) in zip(canonical,blind):
        for x,y in zip(f,g):
            assert translation.setdefault(abs(x),abs(y)) == abs(y)
    # An order fixed on the canonical layout before the blind signs and names arrive.
    canonical_order = minimum_degree_order(marked_counts(canonical,copies),translation)
    original_rows = numbered_rows(blind,copies)
    stats = Counter()
    replays = []
    for decorated in (False,True):
        _,_,blocks = print_native(original_rows,decorated)
        printed = [row for block in blocks for row in block]
        Random(2607).shuffle(printed)
        rows,mode,mapping,checks,records,coordinates = received_pivot_quotient(printed)
        assert mode == decorated and len(rows) == len(original_rows)
        counts = signed_type_counts(coordinates,records)
        supplied = tuple(coordinates[translation[v]][0] for v in canonical_order)
        for order in (supplied,None):
            result = numbered_order_words(printed,order,12)
            wrong, raw_costs = check_marked_rows(rows,result.exterior)
            original_wrong, original_costs = check_marked_rows(original_rows,result.exterior)
            assert (wrong,raw_costs) == (original_wrong,original_costs)
            assert sum(sum(w.values()) for w in counts.values()) == result.observed_marks == 48
            assert result.fit.loss == wrong == 0 and raw_costs == result.costs
            assert tuple(score_every_clause(printed,word) for word in result.words) == raw_costs
            assert max(raw_costs)*32 < 3*len(rows)
            replays.append((decorated,order is None,result.fit.width,result.fit.stored_choices,raw_costs))
            stats["marked pivot replays"] += result.observed_marks
            stats["independent raw clause evaluations"] += 2*len(original_rows)
            stats["all numbered row evaluations"] += 2*len(printed)
            stats["complete physical words"] += len(result.words)
        positive = []
        for p,a,b in rows:
            if p > 0:
                va,ga = coordinates[abs(a)]
                vb,gb = coordinates[abs(b)]
                positive.append((va,vb,1 ^ ga ^ gb ^ (a<0) ^ (b<0)))
        word, partial_floor = opposite_positive_pairs(supplied,positive,counts)
        assert partial_floor == 1
        exterior = {v:word[coordinates[v][0]] ^ coordinates[v][1] for v in checks.sampler.names}
        assert check_marked_rows(original_rows,exterior) == (1,(0,0))
        costs, words = score_native_orientations(printed,rows,decorated,mapping,checks,exterior)
        assert costs == tuple(score_every_clause(printed,w) for w in words) == (0,0)
        stats["zero-loss numbered words"] += 2
        stats["zero-loss literal row checks"] += 2*len(printed)
        # This fixed optimum for the very same signed marks fails the strict native test.
        counterexample = 0xba060bbb899a5081e84b8d51e0e9c14a85
        exterior = {v:(counterexample >> v) & 1 for v in checks.sampler.names}
        assert check_marked_rows(original_rows,exterior) == (0,(156,156))
        costs, words = score_native_orientations(printed,rows,decorated,mapping,checks,exterior)
        assert costs == tuple(score_every_clause(printed,w) for w in words) == (156,156)
        stats["nonpassing optimal-mark words"] += 2
        stats["nonpassing literal row checks"] += 2*len(printed)
    print("connected numbered fixture",replays,flush=True)
    return stats


def independent_counts(inventory,copies):
    counts = defaultdict(Counter)
    prefix = 0
    for frame, repetitions in inventory:
        length = copies*repetitions
        whole, tail = divmod(length,225)
        address_counts = [whole]*225
        for j in range(tail):
            address_counts[(prefix+j) % 225] += 1
        for r,left in enumerate(range(0,30,2)):
            for s,right in enumerate(range(30,60,2)):
                w = address_counts[15*r+s]
                if w:
                    a,b,c,d = frame[left:left+2] + frame[right:right+2]
                    target = 1 ^ (a<0) ^ (b<0) ^ (c<0) ^ (d<0)
                    counts[tuple(sorted(map(abs,(a,b,c,d))))][target] += w
        prefix += length
    return counts


def verify_packing(counts,answer):
    used = Counter()
    for amount, scopes in answer.cycles:
        syndrome, target = set(), 0
        for scope in scopes:
            syndrome.symmetric_difference_update(scope)
            weights = counts[scope]
            target ^= weights[1] > weights[0]
            used[scope] += amount
        assert not syndrome and target == 1
    assert all(used[q] <= abs(w[1]-w[0]) for q,w in counts.items())
    assert sum(min(w[0],w[1]) for w in counts.values()) == answer.floor
    marks = [(q,b,k) for q,w in counts.items() for b,k in w.items()]
    assert raw_quartet_loss(marks,answer.word) == answer.loss == answer.lower


@lru_cache(None)
def signed_template(signs,decorated):
    clause = tuple(-i if b else i for i,b in enumerate(signs,1))
    _,_,blocks = print_native((clause,),decorated)
    return tuple(blocks[0])


def translate_rows(word, frame, pivot_index, slot):
    p = word.exterior_count+1+pivot_index
    a,b = frame[2*slot:2*slot+2]
    names = [0,p,abs(a),abs(b),word.root]
    first = word.root+1+(30*pivot_index+slot)*word.width
    names.extend(range(first,first+word.width))
    return tuple(tuple(-names[-v] if v < 0 else names[v] for v in row)
                 for row in signed_template((slot>=15,a<0,b<0),word.decorated))


def grouped_native_words(bank_section=False):
    stats = Counter()
    cases = []
    for k,heavy,copies in ((2,3,4),(2,4096,450),(8,4096,450)):
        inventory = path_inventory(k,heavy,seed=7411,opposed=True)
        counts = independent_counts(inventory,copies)
        assert counts == marked_counts(inventory,copies)
        sites = {abs(v) for frame,_ in inventory for v in frame}
        answer = certify_quartet_minimum(counts,sites)
        verify_packing(counts,answer)
        count = sum(w.total() for w in counts.values())
        if copies == 450:
            assert (answer.floor,answer.lower) == (4,60)
            assert Counter((price,len(s)) for price,s in answer.cycles) == {(4,4):14}
        else:
            assert answer.loss == 0
        exterior, charged = answer.word, answer.loss
        if bank_section:
            equations = [(abs(f[j]),abs(f[j+1]),1 ^ (f[j]<0) ^ (f[j+1]<0))
                         for f,_ in inventory for j in range(0,30,2)]
            exterior, charged = opposite_positive_pairs(sites,equations,counts)
            assert charged == (answer.loss if copies == 450 else 1)
        costs = []
        for decorated,orientation,anchor in product((False,True),repeat=3):
            word = RepeatedFrameWord(inventory,copies,exterior,orientation,decorated,anchor)
            literal = None
            if copies == 4:
                raw = numbered_rows(inventory,copies)
                _,last,literal = print_native(raw,decorated)
                assert last == word.size
            total = start = 0
            for frame,multiplicity in inventory:
                length = copies*multiplicity
                block_loss = 0
                for slot in range(30):
                    first = translate_rows(word,frame,start,slot)
                    last = translate_rows(word,frame,start+length-1,slot)
                    def failed(rows):
                        return sum(not any(word.bit(abs(v)) == int(v>0) for v in row) for row in rows)
                    n = failed(first)
                    assert failed(last) == n
                    if literal is not None:
                        for j in range(start,start+length):
                            real = literal[30*j+slot]
                            assert tuple(real) == translate_rows(word,frame,j,slot)
                            assert failed(real) == n
                            stats["materialized physical row checks"] += len(real)
                    block_loss += n
                    stats["numbered endpoint rows"] += 2*len(first)
                # Check the full signed bank cost independently of the private encoding.
                raw = sum(not any((word.bit(word.exterior_count+1+start) ^ (j>=15),
                                   word.bit(abs(frame[2*j])) ^ (frame[2*j]<0),
                                   word.bit(abs(frame[2*j+1])) ^ (frame[2*j+1]<0)))
                          for j in range(30))
                assert raw == block_loss
                total += length*block_loss
                start += length
            assert start == count
            costs.append(total)
            stats["original rows at full multiplicity"] += 30*count
            stats["numbered rows at full multiplicity"] += 30*count*(25 if decorated else 19)
            stats["complete random-access words"] += 1
        assert max(costs)*32 < 3*30*count and (not bank_section or not any(costs))
        cases.append((k,heavy,copies,len(counts),answer.floor,charged,count,costs))
    print("weighted fixtures",cases,flush=True)
    return stats


def positive_bank_controls():
    stats = grouped_native_words(bank_section=True)
    for k,heavy,s,seed in product((2,3,5,12),(1,17),(1,2),(None,6100,7411)):
        inventory = path_inventory(k,heavy,seed=seed)
        counts = independent_counts(inventory,225*s)
        sites = {abs(v) for f,_ in inventory for v in f}
        equations = [(abs(f[j]),abs(f[j+1]),1 ^ (f[j]<0) ^ (f[j+1]<0))
                     for f,_ in inventory for j in range(0,30,2)]
        word, exact = opposite_positive_pairs(sites,equations,counts)
        assert exact == 30*s
        assert raw_quartet_loss(((q,b,w) for q,c in counts.items() for b,w in c.items()),word) == exact
        assert all((word[a] ^ word[b]) == target for a,b,target in equations)
        stats["all-core complete-period controls"] += 1
    return stats


if __name__ == "__main__":
    for check in (enumerate_orders,literal_numbered_controls,grouped_native_words,positive_bank_controls):
        print(check.__name__,dict(check()),flush=True)
