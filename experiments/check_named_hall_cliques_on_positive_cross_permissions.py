"""All small positive hosts, named-edge collisions and complete original SAT words."""

from collections import Counter
from itertools import combinations
from random import Random

from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from naming_hall_cliques_on_positive_cross_permissions import hall_clique, native_wires, sparse_price
from shared_inversions_for_maximum_cardinality_matching import maxima, partial_matchings, three_maximum, weight_maximum


def catalogue(n):
    rectangles = []
    for p in range(1, n+1):
        for left in combinations(range(n), p):
            for right in combinations(range(n), n+1-p):
                edges = sum(1 << (n*i+j) for i in left for j in right)
                word = sum(1 << i for i in left) + sum(1 << (n+j) for j in right)
                rectangles.append((edges, word))
    return rectangles


def read(wires, values, position):
    return sum(((values[w] >> position) & 1) << i for i,w in enumerate(wires))


def deletion_game(n, *, all_prices=False):
    """Every named word can be killed by any one of its required positive cross bits."""
    rectangles = catalogue(n)
    limit = 1 << (n*n)
    length = [0]*limit
    menus = []
    for g in range(limit):
        valid = [(rectangle, word) for rectangle,word in rectangles if rectangle & ~g == 0]
        menus.append([w for _,w in valid])
        if valid:
            prices = []
            for rectangle,_ in valid:
                worst = 0
                bits = rectangle
                while bits:
                    bit = bits & -bits
                    bits -= bit
                    worst = max(worst, length[g^bit])
                prices.append(1+worst)
            length[g] = min(prices)
    return (length if all_prices else length[-1]), menus


def small():
    records = []
    for n in range(1,5):
        price, menus = deletion_game(n)
        assert price == (1,3,5,8)[n-1]
        for a in range(n//2+1):
            program = hall_clique(n, small_shore=a)
            circuit = program.circuit
            assert len(circuit.inversions) == circuit.ops.count(2) == (program.levels-1).bit_length()
            for start in range(0,len(menus),256):
                graphs = list(range(start,min(start+256,len(menus))))
                values = circuit.evaluate(pack(graphs,n*n), (1 << len(graphs))-1)
                for pos,g in enumerate(graphs):
                    output = read([x[0] for x in program.vertices], values, pos)
                    if menus[g]:
                        assert output in menus[g]
                        negative = read([x[1] for x in program.vertices], values, pos)
                        assert output ^ negative == (1 << (2*n))-1
                    else:
                        assert output == 0
            records.append((n,a,len(menus),sum(map(bool,menus)),len(circuit.inversions),price))
    return records


def independent_set(n, omitted, matching):
    """Alternating closure by explicit set iteration on the actual missing edges."""
    left = {i for i in range(n) if not (matching >> (n*i)) & ((1 << n)-1)}
    right = set()
    while True:
        new_right = {j for j in range(n) if any(omitted >> (n*i+j) & 1 for i in left)}
        new_left = left | {i for i in range(n) if any(matching >> (n*i+j) & 1 for j in new_right)}
        if (left,right) == (new_left,new_right):
            break
        left,right = new_left,new_right
    return sum(1 << i for i in left) + sum(1 << (n+j) for j in range(n) if j not in right)


def matching_comparison():
    n = 3
    _, menus = deletion_game(n)
    words = partial_matchings(n)
    comparisons = multiple = 0
    for y,menu in enumerate(menus):
        if not menu:
            continue
        choices = maxima(511^y, words)
        left_closures = {independent_set(n,511^y,w) for w in choices}
        assert len(left_closures) == 1
        eligible = left_closures.pop()
        assert eligible.bit_count() == 2*n-choices[0].bit_count()
        assert any(not (w & ~eligible) for w in menu)
        comparisons += len(choices)
        multiple += len(choices)>1
    # Both predecessors actually return identical named maximum words on these different graphs.
    for program in (three_maximum(), weight_maximum(3)):
        values = program.circuit.evaluate(pack([511^54, 511^56],9), 3)
        assert [read(program.incidence,values,i) for i in range(2)] == [129,129]
    assert menus[54] == [51] and menus[56] == [58]
    assert menus[27] == [27] and menus[58] == [58]
    left, right = maxima(511^27,words), maxima(511^58,words)
    assert len(left) == len(right) == 4 and min(left) == min(right) == 68
    return sum(map(bool,menus)), comparisons, multiple


def has_perfect(n, graph):
    partner = {}
    def augment(i, seen):
        for j in range(n):
            if j in seen or not (graph >> (n*i+j)) & 1:
                continue
            seen.add(j)
            if j not in partner or augment(partner[j],seen):
                partner[j] = i
                return True
        return False
    return all(augment(i,set()) for i in range(n))


def large():
    n = 17
    rng = Random(17403)
    p = hall_clique(n)
    assert (p.small_shore,p.cutoff,p.levels,len(p.circuit.inversions)) == (3,55,254,8)
    all_bits = (1 << (n*n))-1
    diagonal = sum(1 << (n*i+i) for i in range(n))
    graphs = [0,all_bits,all_bits^diagonal,diagonal]
    for size in (2,3,4,7,12):
        left = rng.sample(range(n),size)
        right = rng.sample(range(n),n+1-size)
        graphs.append(sum(1 << (n*i+j) for i in left for j in right))
    for m in (17,32,45,54,55,56,57,80,150,251):
        graphs.append(sum(1 << e for e in rng.sample([e for e in range(n*n) if not diagonal>>e&1],m)))
        row = rng.randrange(n)
        fixed = set(range(row*n,(row+1)*n))
        graphs.append(sum(1 << e for e in fixed | set(rng.sample(sorted(set(range(n*n))-fixed),m-n))))
    v = p.circuit.evaluate(pack(graphs,n*n),(1 << len(graphs))-1)
    classes = Counter()
    for pos,g in enumerate(graphs):
        word = read([w[0] for w in p.vertices],v,pos)
        yes = not has_perfect(n,all_bits^g)
        classes[g.bit_count()<=p.cutoff,yes] += 1
        if yes:
            assert word.bit_count() == n+1
            assert all(g>>(n*i+j)&1 for i in range(n) if word>>i&1
                       for j in range(n) if word>>(n+j)&1)
            assert read([w[1] for w in p.vertices],v,pos) == ((1 << (2*n))-1)^word
        else:
            assert word == 0
    # No floating-point test of a nearly dyadic endpoint.
    for j in range(4,85):
        side = (1<<j)+1
        assert sparse_price(side,side//5)[0] <= 1 << (2*j)
    return len(p.circuit.ops),p.levels,len(p.circuit.inversions),dict(classes)


def literal_cases(n, isolates, input_masks):
    p = hall_clique(n)
    base = len(p.circuit.ops)
    original_inversions = len(p.circuit.inversions)
    vertices = 2*n+isolates
    host = PermissionHost(vertices,n+1)
    physical = native_wires(p,host)
    assert len(p.circuit.inversions) == original_inversions
    values = p.circuit.evaluate(pack(input_masks,n*n),(1<<len(input_masks))-1)
    answer = []
    for pos,g in enumerate(input_masks):
        named = read([w[0] for w in p.vertices],values,pos)
        selected = {i+1 for i in range(2*n) if named>>i&1}
        raw = bytearray((values[w]>>pos)&1 for w in physical)
        reference = host.lift(selected) + bytearray(3*len(host.permissions))
        assert raw == reference
        graph = [int(i<2*n and j<2*n and (i//n == j//n or g>>(n*i+j-n)&1))
                 for i,j in combinations(range(vertices),2)]
        private = list(host.printed_permissions(graph))
        for block in (host.clauses,private):
            assert all(any(raw[abs(lit)] == (lit>0) for lit in clause) for clause in block)
        answer.append((g,named,len(host.clauses)+len(private)))
    return base,len(p.circuit.ops),len(physical)-1,answer


def literal(isolates):
    return literal_cases(3, isolates, [27, 54, 56, 58, 511])


if __name__ == '__main__':
    print('exhaustive signed circuits and forced deletion signatures',small(),flush=True)
    print('positive inputs, maximum matching comparisons, inputs with multiple maxima',matching_comparison(),flush=True)
    print('side seventeen circuit, level count, NOTs, sparse/dense cases',large(),flush=True)
    print('direct full physical wire outputs, odd and even padding',literal(1),literal(2),flush=True)
