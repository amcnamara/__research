"""Literal connected seed placements and an ordinary XOR circuit that locates a violated parity row."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from honest_parity_restrictions_for_clause_search import sample_partial_solution
from linear_sketches_and_partial_native_parity_blocks import repeated_simplex
from masked_linear_sketches_with_all_wires_exposed import (
    Listing, belongs, bits, bridge_source, masked_program, row_basis, xor_terms,
)


def clause_mask(clause, columns, universe):
    value = 0
    for lit in clause:
        col = columns[abs(lit)-1]
        value |= col if lit>0 else universe ^ col
    return value


def check_pairs(listing, sketch, stats):
    """Enumerate all possible surviving pairs by seed bucket, skipping individual local identities."""
    n = listing.n
    old = (1<<n)-1
    bases = {}
    def allowed(label, sites):
        if sites not in bases:
            bases[sites] = row_basis([*sketch, *(1<<i for i in bits(sites))])
        return belongs(label & old, bases[sites])

    buckets = defaultdict(list)
    special = []
    for j, label in enumerate(listing.labels):
        buckets[label>>n].append(j)
        if not allowed(label, listing.local[j]):
            if label >> n == 0:
                return False
            special.append(j)
    for j in special:
        for t in buckets[listing.labels[j]>>n]:
            if not allowed(listing.labels[j]^listing.labels[t], listing.local[j]|listing.local[t]):
                return False
    count = len(listing.labels)
    stats["all singleton and pair locations in certified native listings"] += count+comb(count,2)
    stats["surviving native pair characters"] += sum(comb(len(group),2) for group in buckets.values())
    return True


def connected_sites(stats):
    q, k = 5, 24
    core = [tuple(-j if pattern>>z&1 else j for z,j in enumerate(scope))
            for scope in combinations(range(1,q+1),3) for pattern in range(8)]
    extended, seeds, guards = bridge_source(core,k)
    assert len(core)//8*32 > 3*len(extended)
    for mode in ("source","bare","decorated"):
        if mode == "source":
            n, total, before, after = q, q+2*k, [[c] for c in core], [[c] for c in extended]
            sketch = [23, 25]
        else:
            decorated = mode=="decorated"
            _, n, before = print_native(core,decorated)
            _, total, after = print_native(extended,decorated)
            sketch = repeated_simplex(n,3)
        address = list(range(q)) + list(range(q+2*k,n+2*k))
        def remap(literal):
            return (1 if literal>0 else -1)*(address[abs(literal)-1]+1)
        assert [[tuple(map(remap,c)) for c in block] for block in before] == after[:len(core)]
        rng = Random(41001+n)
        for _ in range(40):
            rows = [rng.getrandbits(n) for _ in range(k)]
            listing, outputs = masked_program(n,sketch,rows)
            if check_pairs(listing,sketch,stats):
                break
        else:
            raise AssertionError("no certified public matrix at the declared number of seed sites")

        samples = 16*(1<<len(sketch))
        universe = (1<<samples)-1
        words, answers = [], []
        for beta in range(1<<len(sketch)):
            rhs = [1-2*(beta>>i&1) for i in range(len(sketch))]
            for _ in range(16):
                words.append(sample_partial_solution(n,sketch,rhs,range(len(sketch)),rng))
                answers.append(beta)
        old = [sum((word>>i&1)<<j for j,word in enumerate(words)) for i in range(n)]
        fresh = [rng.getrandbits(samples) for _ in range(k)]
        physical = [None]*total
        for j, a in enumerate(address):
            physical[a] = old[j]
        for seed, guard, value in zip(seeds,guards,fresh):
            physical[seed-1], physical[guard-1] = value, universe
        if mode != "source":
            root = old[q]
            at = n+2*k
            for _ in range(k):
                for relative in (0,0,1):
                    physical[at:at+3] = [universe^root if relative else root,universe,universe]
                    at += 3
                    if decorated:
                        physical[at] = universe^root
                        at += 1
                physical[at] = 0
                at += 1
            assert at == total
        assert None not in physical
        for j, block in enumerate(after):
            for index, clause in enumerate(block):
                actual = clause_mask(clause,physical,universe)
                if j < len(core):
                    assert actual == clause_mask(before[j][index],old,universe)
                else:
                    assert actual == universe
                stats["literal connected source or numbered rows"] += samples
        inputs = [physical[a] for a in address]+[physical[a-1] for a in seeds]
        values = listing.evaluate(inputs)
        for j, node in enumerate(outputs):
            assert values[node] == sum(((b>>j)&1)<<i for i,b in enumerate(answers))
        all_values = physical+values[listing.inputs:]
        gate_address = address+[a-1 for a in seeds]+list(range(total,len(all_values)))
        for clause in listing.definitions():
            placed = tuple((gate_address[abs(v)-1]+1)*(1 if v>0 else -1) for v in clause)
            assert clause_mask(placed,all_values,universe) == universe
            stats["numbered circuit rows on actual source seed sites"] += samples
        stats["complete conditional native or raw words"] += samples


def parity_minimum(n, rows, charges):
    # Unnormalized Walsh transform of the signed row measure gives agreements minus failures.
    values = [0]*(1<<n)
    for row, bit in zip(rows,charges):
        values[row] += 1-2*bit
    for site in range(n):
        step = 1<<site
        for left in range(0,len(values),2*step):
            for j in range(left,left+step):
                a,b = values[j], values[j+step]
                values[j], values[j+step] = a+b,a-b
    return [(len(rows)-v)//2 for v in values]


def odd_dependency(rows, charges):
    pivots = {}
    for i, raw in enumerate(rows):
        label, witness = raw, 1<<i
        while label and label.bit_length()-1 in pivots:
            other, piece = pivots[label.bit_length()-1]
            label, witness = label^other, witness^piece
        if label:
            pivots[label.bit_length()-1] = label, witness
    chosen = (1<<len(rows))-1
    charge_mask = sum(v<<i for i,v in enumerate(charges))
    for remove in range(len(rows)):
        chosen ^= 1<<remove
        witness = chosen
        value = xor_terms(rows[j] for j in bits(chosen))
        while value:
            other, piece = pivots[value.bit_length()-1]
            value, witness = value^other, witness^piece
        if (witness&charge_mask).bit_count()&1:
            return list(bits(witness))
    raise AssertionError("missing long odd dependency")


def print_diagnostic(n, rows, charges, chosen, free_output):
    listing = Listing(n,0)
    tree = []
    def build(ids):
        if len(ids)==1:
            index = ids[0]
            a,b,c = bits(rows[index])
            node = listing.emit((listing.emit((a,b),"row parity"),c),"row parity")
            item = (node,charges[index],index,None,None)
        else:
            mid = len(ids)//2
            left,right = build(ids[:mid]),build(ids[mid:])
            l,r = tree[left],tree[right]
            node = listing.emit((l[0],r[0]),"diagnostic sum")
            item = (node,l[1]^r[1],None,left,right)
        tree.append(item)
        return len(tree)-1

    root = build(chosen)
    assert listing.labels[tree[root][0]] == 0 and tree[root][1] == 1
    wire = listing.zero
    for site in bits(free_output):
        wire = listing.emit((wire,site),"ordinary output")
    output = listing.emit((wire,tree[root][0]),"output including the diagnostic")
    assert listing.labels[output] == free_output
    return listing,tree,root


def diagnostic_control(stats):
    n = 16
    rows = [sum(1<<i for i in triple) for triple in combinations(range(n),3)]
    rng = Random(11991)
    charges = [rng.getrandbits(1) for _ in rows]
    losses = parity_minimum(n,rows,charges)
    floor = min(losses)
    assert floor*32 > 3*(4*len(rows)+24)
    chosen = odd_dependency(rows,charges)
    listing,tree,root = print_diagnostic(n,rows,charges,chosen,(1<<n)-1)
    protected, protected_outputs = masked_program(n,[(1<<n)-1],[rng.getrandbits(n) for _ in range(24)])
    assert check_pairs(protected,[(1<<n)-1],stats)
    source, lookup = [], {}
    for i, (mask, charge) in enumerate(zip(rows,charges)):
        for corner in range(8):
            if (corner.bit_count() & 1) != charge:
                lookup[i,corner] = len(source)
                source.append(tuple(-(j+1) if corner>>t&1 else j+1 for t,j in enumerate(bits(mask))))
    extended, _, _ = bridge_source(source,24)
    native = [print_native(extended,mode) for mode in (False,True)]
    for trial in range(512):
        word = rng.randrange(1<<n)
        values = listing.evaluate([word>>i&1 for i in range(n)])
        private = rng.getrandbits(24)
        protected_values = protected.evaluate([word>>i&1 for i in range(n)]+[private>>i&1 for i in range(24)])
        assert protected_values[protected_outputs[0]] == values[-1] == word.bit_count()%2
        stats["matching honest outputs of two actual circuit listings"] += 1
        assert losses[word] == sum(((word&r).bit_count()&1)!=b for r,b in zip(rows,charges))
        here, reads = root, 0
        while tree[here][2] is None:
            _,_,_,l,r = tree[here]
            node, expected = tree[l][:2]
            here = l if values[node] != expected else r
            reads += 1
        row = tree[here][2]
        assert reads <= (len(chosen)-1).bit_length()
        pattern = sum((word>>j&1)<<t for t,j in enumerate(bits(rows[row])))
        pos = lookup[row,pattern]
        assert not clause_mask(source[pos], [word>>j&1 for j in range(n)], 1)
        for _, width, blocks in native:
            full = word | rng.getrandbits(width-n)<<n
            failed = [j for j,c in enumerate(blocks[pos])
                      if all((full>>(abs(v)-1)&1) != int(v>0) for v in c)]
            assert failed
            stats["native row alternatives after a logarithmic diagnostic"] += len(blocks[pos])
        stats["logarithmic diagnostic paths"] += 1
    stats["full source words in the Walsh gap certificate"] += len(losses)
    print("parity checks, minimum failures, contradictory tree leaves",len(rows),floor,len(chosen))


def main():
    stats = Counter()
    connected_sites(stats)
    diagnostic_control(stats)
    for key, value in stats.items():
        print(value,key)


if __name__ == "__main__":
    main()
