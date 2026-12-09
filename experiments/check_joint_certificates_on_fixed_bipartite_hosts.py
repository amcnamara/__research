"""Score both original certificate fields on public hosts and signed path projections."""

from itertools import permutations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_a_single_stock_file_on_signed_path_projections import header_body, read_board, vertex_positions
from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph
from check_joint_matching_and_hall_witnesses import witness_menus
from check_named_hall_cliques_on_positive_cross_permissions import has_perfect, read
from check_one_degree_file_on_original_matching_supergraphs import dimacs_rows, score_repair
from check_shared_negations_on_matching_products import pack
from complementary_matching_ports_in_one_protected_proof import packed_projection, triangular_projection
from forced_changes_of_named_bipartite_matching_witnesses import mask_of
from joint_certificates_on_fixed_bipartite_hosts import fixed_host_certificates, signed_projection_certificates
from naming_hall_cliques_on_positive_cross_permissions import native_wires
from signed_path_projection_into_known_matching_degrees import path_projection, positive_permission_circuit
from width_three_consequences_of_numbered_clique_panels import public_host


def bits(mask, size):
    return [e for e in range(size) if mask >> e & 1]


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & mask


def check_words(n, program, optional, permissions, *, falling_tag=False, zero_padding=False):
    inputs = [sum(((y >> e) & 1) << k for k,e in enumerate(optional)) for y in permissions]
    values = program.circuit.evaluate(pack(inputs,len(optional)), (1 << len(inputs))-1)
    full = (1 << (n*n))-1
    answers = []
    for position,y in enumerate(permissions):
        hall = (values[program.tag] >> position & 1) ^ falling_tag
        matching = read(program.matching,values,position)
        vertices = read([pair[0] for pair in program.vertices],values,position)
        assert bool(hall) != has_perfect(n, full ^ y)
        if hall:
            assert not zero_padding or matching==0
            assert vertices.bit_count() == n+1
            assert all(y >> (i*n+j) & 1 for i in range(n) if vertices >> i & 1
                       for j in range(n) if vertices >> (n+j) & 1)
            negative = read([pair[1] for pair in program.vertices],values,position)
            assert negative == ((1 << (2*n))-1)^vertices
        else:
            assert not zero_padding or vertices==0
            assert not matching & y and matching.bit_count()==n and has_perfect(n,matching)
        answers.append((hall,vertices if hall else matching))
    return answers


def all_hosts():
    receipts = []
    for n in range(1,4):
        full = (1 << (n*n))-1
        menus = witness_menus(n)
        orders = [mask_of(order) for order in permutations(range(n))]
        comparisons = coefficients = 0
        for host in range(full+1):
            eligible = 0
            for word in orders:
                if word & ~host == 0:
                    eligible |= word
            ranks = eligible.bit_count()
            # All outside-support optional edges are physically missing in this restriction.
            if ranks:
                coefficient = sum((-1)**(ranks-sub.bit_count()) * bool(menus[(full^host)|sub][1])
                                  for sub in subsets(eligible))
                assert abs(coefficient)==1
                coefficients += 1
            fixed_sets = subsets(host) if n<=2 else (0,)
            for fixed in fixed_sets:
                allowed = list(subsets(host^fixed))
                actual = [(full^host)|y for y in allowed]
                for free in (False,True):
                    built = fixed_host_certificates(n,host,fixed_missing=fixed,free_padding=free)
                    assert built.support == eligible
                    program = built.program
                    paid = len(program.circuit.inversions)
                    assert paid == program.circuit.ops.count(2)
                    if fixed==0:
                        expected = (ranks-int(free and ranks>0)).bit_length()
                        assert paid == expected
                    answers = check_words(n,program,built.optional,actual,zero_padding=not free)
                    assert all(word in menus[y][tag] for y,(tag,word) in zip(actual,answers,strict=True))
                    comparisons += len(actual)
        receipts.append((n,full+1,coefficients,comparisons))
    return receipts


def lower_triangle(n):
    return sum(1 << (n*i+j) for i in range(n) for j in range(i+1))


def dense_hosts():
    rng = Random(306153)
    receipts = []
    for n in (8,12,16):
        host = lower_triangle(n)
        full = (1 << (n*n))-1
        diagonal = mask_of(tuple(range(n)))
        raw = [(full^host)|sub for sub in (0,host,diagonal,host^diagonal)]
        raw += [(full^host)|(rng.getrandbits(n*n)&host&~diagonal)|(1 << (i*n+i))
                for i in range(n)]
        for free in (False,True):
            built = fixed_host_certificates(n,host,free_padding=free)
            assert built.support == diagonal
            assert len(built.program.circuit.inversions)==(n-int(free)).bit_length()
            answers = check_words(n,built.program,built.optional,raw,zero_padding=not free)
            assert {w for tag,w in answers if not tag}=={diagonal}
            receipts.append((n,len(built.optional),free,len(built.program.circuit.ops),
                             len(built.program.circuit.inversions),len(raw)))
    return receipts


def physical_word(n, built, receive, printed):
    """Read a received permission word, restore physical wires, and score them on the true print."""
    original = public_host(2*n+2)
    p = built.program
    wires = native_wires(p,original)
    values = p.circuit.evaluate([receive >> e & 1 for e in built.optional],1)
    assert values[p.tag]
    named = read([pair[0] for pair in p.vertices],values,0)
    picked = {i+1 for i in bits(named,2*n)}
    physical = bytearray(values[w] for w in wires)
    assert physical == original.lift(picked)+bytearray(3*len(original.permissions))
    switches = list(original.printed_permissions(co_graph(n, ((1 << (n*n))-1)^printed)))
    assert all(any(physical[abs(l)]==(l>0) for l in row) for row in original.clauses)
    failed = [tuple(row) for row in switches if not any(physical[abs(l)]==(l>0) for l in row)]
    return named,len(physical)-1,len(original.clauses)+len(switches),failed


def false_clique():
    safe = fixed_host_certificates(2,13,free_padding=True)
    naive = fixed_host_certificates(2,safe.support,free_padding=True)
    # Naive pruning changes the real permission 10 to 14 before choosing a Hall witness.
    good = physical_word(2,safe,10,10)
    bad = physical_word(2,naive,14,10)
    assert safe.support==9 and good[0]==11 and bad[0]==14 and len(good[-1])==0 and len(bad[-1])==1
    assert len(safe.program.circuit.inversions)==len(naive.program.circuit.inversions)==1
    falling = fixed_host_certificates(2,13,free_padding=True,falling_tag=True)
    assert len(falling.program.circuit.inversions)==2
    check_words(2,falling.program,falling.optional,[2|u for u in subsets(13)],falling_tag=True)
    return good,bad


def layout_masks(layout):
    host = sum(1<<e for e,label in enumerate(layout.cells) if label)
    fixed = sum(1<<e for e,label in enumerate(layout.cells) if label==layout.n*layout.n+1)
    return host,fixed


def projections():
    receipts = []
    for writer in (path_projection,packed_projection,triangular_projection):
        layout = writer(2)
        n = layout.size
        size = n*n
        full = (1 << size)-1
        host,fixed = layout_masks(layout)
        actual = [full^layout.image(old) for old in range(16)]
        rewriter, _ = positive_permission_circuit(layout)
        assert sum(table==1 and len(parents)==1 for table,parents in rewriter.gates)==3
        both = signed_projection_certificates(layout)
        assert len(both.circuit.inversions)==both.circuit.ops.count(2)==0
        answers = check_words(n,both,range(size),actual,zero_padding=True)
        for old,(tag,word) in enumerate(answers):
            if tag:
                left,right = layout.pull_clique(set(bits(word&((1<<n)-1),n)), set(bits(word>>n,n)))
                assert len(left)+len(right)>=3 and all(not (old>>(2*i+j)&1) for i in left for j in right)
            else:
                matching = tuple(next(j for j in range(n) if word>>(n*i+j)&1) for i in range(n))
                old_word = mask_of(layout.pull_matching(matching))
                assert old_word & ~old==0
        prices = []
        all_independent = [(full^host)|sub for sub in subsets(host^fixed)]
        for free in (False,True):
            built = fixed_host_certificates(n,host,fixed_missing=fixed,free_padding=free)
            check_words(n,built.program,built.optional,all_independent,zero_padding=not free)
            prices.append(len(built.program.circuit.inversions))
        active = (built.support & ~fixed).bit_count()
        receipts.append((writer.__name__,n,host.bit_count(),built.support.bit_count(),active,
                         prices,len(all_independent),len(both.circuit.ops)))
    assert [r[4] for r in receipts]==[4,8,4]
    assert [r[5] for r in receipts]==[[3,2],[4,3],[3,2]]
    return receipts


def path_native():
    layout = path_projection(2)
    n = layout.size
    size = n*n
    full = (1 << size)-1
    host,fixed = layout_masks(layout)
    lower = fixed_host_certificates(n,host,fixed_missing=fixed,free_padding=True)
    signed = signed_projection_certificates(layout)
    original_host = public_host(2*n+2)
    old_host = public_host(2*layout.n+2)
    names = vertex_positions(original_host,2*n+2)
    body,count = header_body(original_host)
    programs = [(p,coords,native_wires(p,original_host))
                for p,coords in ((lower.program,lower.optional),(signed,range(size)))]
    results = []
    with TemporaryDirectory(prefix='fixed-host-path-') as work:
        target = Path(work)/'received.cnf'
        for source in (0,3,9):
            switches = original_host.printed_permissions(co_graph(n,layout.image(source)))
            with target.open('wb') as out:
                out.write(body)
                out.write(dimacs_rows(switches))
            # The search receives permission bits read from the actual numbered target.
            missing = read_board(original_host,n,target,len(body))
            y = full^missing
            for p,coords,wires in programs:
                values = p.circuit.evaluate([y>>e&1 for e in coords],1)
                assert bool(values[p.tag]) == (source!=9)
                if values[p.tag]:
                    word = bytearray(values[w] for w in wires)
                    named = read([pair[0] for pair in p.vertices],values,0)
                    chosen = {i for i,position in enumerate(names) if word[position]}
                    assert chosen == set(bits(named,2*n))
                    assert word == original_host.lift({i+1 for i in chosen})+bytearray(3*len(original_host.permissions))
                    left,right = layout.pull_clique(chosen & set(range(n)),{i-n for i in chosen if i>=n})
                    assert len(left)+len(right)>=3 and all(not (source>>(2*a+b)&1) for a in left for b in right)
                    old_names = sorted([*left,*(layout.n+j for j in right)])[:layout.n+1]
                    old_word = old_host.lift({i+1 for i in old_names})+bytearray(3*len(old_host.permissions))
                    old_switches = list(old_host.printed_permissions(co_graph(layout.n,source)))
                    assert all(any(old_word[abs(l)]==(l>0) for l in row)
                               for block in (old_host.clauses,old_switches) for row in block)
                    digest,total = score_repair(target,word,expected_rows=count)
                    results.append((source,named,len(word)-1,total,digest,old_names))
                else:
                    mask = read(p.matching,values,0)
                    order = tuple(next(j for j in range(n) if mask>>(n*i+j)&1) for i in range(n))
                    assert not mask & y and mask.bit_count()==n and len(set(order))==n
                    assert mask_of(layout.pull_matching(order))==9
                    results.append((source,mask,layout.pull_matching(order)))
    assert len(signed.circuit.inversions)==0 and len(lower.program.circuit.inversions)==2
    return results,len(lower.program.circuit.ops),len(signed.circuit.ops)


if __name__=='__main__':
    print('fixed hosts, nonzero full coefficients and named words', all_hosts(), flush=True)
    print('a failing native word after deleting one unused edge, beside its repair', false_clique(), flush=True)
    print('dense triangular host gate arrays', dense_hosts(), flush=True)
    print('independent target permissions and signed input boards', projections(), flush=True)
    print('two restored twelve-vertex path target words', path_native(), flush=True)
