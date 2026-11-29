"""Check shared old scopes, the half-row actions, and sparse parity consequences."""

from array import array
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from companion_width_on_one_four_corner_matrix import CompanionLayout, locally_flat_rhs
from counting_logic_through_reference_hubs import expand_base
from counting_rounds_on_doubled_four_corner_prints import ball_gauge, layer_edges
from robust_matching_repairs_on_four_row_lifts import clause_gate_blocks, colored_links
from stable_signed_colors_on_robust_reprints import reference_translate, translated_links


def actual_template(charge):
    program = expand_base([((1,2,3),charge)])
    # Select the lifted equation in which all three copy bits are zero.
    block = list(clause_gate_blocks(program[:4]))
    roles = []
    for c,gates in enumerate(block):
        for g,(a,b,z,_) in enumerate(gates):
            for m,x in enumerate((0,a,0,b,z,z)):
                if x in (0,1,3,5):
                    roles.append((c,g,m,x))
    assert Counter(x for *_,x in roles)=={0:36,1:6,3:6,5:6}
    return roles


def scheduled_ports():
    counts = Counter()
    patterns = [actual_template(i) for i in (0,1)]
    for s,b in ((1,1),(1,3),(2,4),(3,9)):
        layout = CompanionLayout(s,b)
        edges = layer_edges(layout.width,layout.degree,Random(903+b))
        rhs = [Random(8000+i).randrange(2) for i in range(layout.rows)]
        baseline = None
        for charged in (False,True):
            refs = []
            ports = defaultdict(list)
            for e,u,v,r in layout.packets():
                abit,bbit,cbit = r,r^u^(rhs[e] if charged else 0),v
                for c,g,m,role in patterns[u^v]:
                    item = (e,u,v,c,g,m)
                    if role==0:
                        refs.append((item,r))
                    elif role==5:
                        ports[2,layout.third(e),cbit].append((item,r))
                    else:
                        i = int(role==3)
                        ports[i,edges[e][i],(abit,bbit)[i]].append(item)
            assert all(refs[reference_translate(i,layout.reference_side)]==(mark,r^1)
                       for i,(mark,r) in enumerate(refs))
            for i in range(layout.width):
                for bit in (0,1):
                    seq = ports[2,i,bit]
                    assert len(seq)==(12*s)**2
                    assert all(seq[reference_translate(j,12*s)]==(mark,r^1)
                               for j,(mark,r) in enumerate(seq))
                    assert ports[0,i,0]==ports[0,i,1] and ports[1,i,0]==ports[1,i,1]
            if baseline is not None:
                assert ports==baseline
            baseline = ports
            counts['reference sheet positions'] += len(refs)
            counts['third-wire sheet positions'] += sum(len(p) for (i,_,_),p in ports.items() if i==2)
    return dict(counts)


def same_matrix():
    layout = CompanionLayout(1,1)
    edges = [(i%3,i%3) for i in range(18)]
    rhs = [(i//3)%2 for i in range(18)]
    sites = [tuple((v+1)//2 for v in layout.names(edge,e,(0,0,0)))
             for e,edge in enumerate(edges)]
    by_charge = []
    for charges in ([0]*18,rhs):
        old = layout.clauses(edges,charges)
        standard = expand_base(list(zip(sites,charges)))
        assert Counter(old)==Counter(standard)
        by_charge.append(old)
    yes,no = by_charge
    unsigned = lambda c:tuple(map(abs,c))
    assert Counter(map(unsigned,yes))==Counter(map(unsigned,no))
    assert all(any(((abs(a)-1)%2)^(a<0) for a in c) for c in yes)
    corners = defaultdict(Counter)
    for c in no:
        corners[unsigned(c)][tuple(a<0 for a in c)] += 1
    assert all(len(v)==8 and len(set(v.values()))==1 for v in corners.values())
    assert sum(next(iter(v.values())) for v in corners.values())==72
    return len(yes),len(corners),72


def local_protection():
    counts = Counter()
    for n in (32,48,64,80):
        degree = 4
        rows = n*degree
        fixed = [set() for _ in range(rows)]
        for i in range(rows):
            j = (i+1)%rows
            fixed[i].add(j)
            fixed[j].add(i)
        edges = layer_edges(n,degree,Random(970+n))
        rhs,frozen,graph = locally_flat_rhs(fixed,edges,n,5,Random(n))
        assert frozen and set(rhs)=={0,1} and all(rhs[e]==0 for e in frozen)
        for i in range(len(graph)):
            assert ball_gauge(graph,i,2,rhs,rows+n) is not None
        counts['frozen low ports'] += len(frozen)
        counts['retained random charges'] += rows-len(frozen)
        counts['exactly paired balls'] += len(graph)
    return dict(counts)


def physical_backgrounds():
    counts = Counter()
    for b in (1,2,3):
        layout = CompanionLayout(1,b)
        edges = layer_edges(layout.width,layout.degree,Random(310+b))
        scopes = [(a,layout.width+j,2*layout.width+layout.third(e)) for e,(a,j) in enumerate(edges)]
        assert set(Counter(v for c in scopes for v in c).values())=={layout.degree}
        for t in (1,2,3):
            for subset in combinations(scopes,t):
                boundary = sum(v==1 for v in Counter(x for c in subset for x in c).values())
                counts['row subsets inspected'] += 1
                counts['above half-sized unique boundary'] += (2*boundary>t)
        fixed = layout.background()
        assert all(len(fixed[e])==145 for e in range(layout.rows))
        rhs,frozen,graph = locally_flat_rhs(fixed,edges,layout.width,4,Random(b))
        assert all(ball_gauge(graph,v,1,rhs,len(fixed)+layout.width) is not None
                   for v in range(layout.rows))
        counts['actual graph vertices'] += len(graph)
        counts['frozen actual charges'] += len(frozen)
        counts['free actual charges'] += layout.rows-len(frozen)
    assert counts['frozen actual charges'] and counts['free actual charges']
    return dict(counts)


def consequence_spaces():
    # A ternary path with private leaves has boundary at least the number of selected rows.
    m = 13
    rows = [(1<<i)|(1<<(i+1))|(1<<(m+1+i)) for i in range(m)]
    charges = [Random(4049+i).randrange(2) for i in range(m)]
    local = [(0,0,0)]
    for mask,bit in zip(rows,charges):
        local += [(w^mask,d^bit,l+1) for w,d,l in local]
    assert all(w.bit_count()>=t for w,_,t in local)
    tests = forced = 0
    rng = Random(29)
    for _ in range(600):
        i = rng.randrange(m)
        chosen = list({i,i+1,m+1+i,rng.randrange(2*m+1)})
        rng.shuffle(chosen)
        mark = (sum(1<<a for a in chosen[:-1]),sum(1<<a for a in chosen))
        allowed = []
        for region in mark:
            equations = [(w,d) for w,d,sz in local if sz<=12 and not w&~region]
            valid = set()
            active = [v for v in chosen if (region>>v)&1]
            for bits in product((0,1),repeat=len(active)):
                u = sum(b<<v for b,v in zip(bits,active))
                if all((u&w).bit_count()%2==d for w,d in equations):
                    valid.add(u)
            assert valid
            allowed.append(valid)
        assert allowed[0]=={u&mark[0] for u in allowed[1]}
        tests += 1
        forced += (len(allowed[1])<1<<len(chosen))
    return len(local),tests,forced


def full_native():
    layout = CompanionLayout(1,1)
    edges = layer_edges(layout.width,layout.degree,Random(1977))
    charges = [j%2 for _,j in edges]
    start = layout.lift(edges,[0]*layout.rows)
    finish = layout.lift(edges,charges)
    gates = len(start.gates)
    assert len(finish.gates)==gates==14*8*layout.rows
    counts = Counter()
    for delta in (0,1):
        gate_map = []
        for index,(_,_,_,r) in enumerate(layout.packets()):
            other = index+(1-2*r)*layout.batch*delta
            gate_map.extend(range(14*other,14*other+14))
        modules = array('i',[-1])*len(start.modules)
        for g,other in enumerate(gate_map):
            for i in range(6):
                modules[6*g+i] = 6*other+i
        wires = {0:0}
        for i in range(3*layout.width):
            shore,position = divmod(i,layout.width)
            change = (delta,delta^(position%2),0)[shore]
            for bit in (0,1):
                wires[1+2*i+bit] = 1+2*i+(bit^change)
        for g,k in enumerate(gate_map):
            if start.gates[g][2]:
                wires[start.gates[g][2]] = finish.gates[k][2]
        for w,path in start.hubs.items():
            dest = finish.hubs[wires[w]]
            side = isqrt(len(path))
            assert len(path)==len(dest)==side*side
            translated = w==0 or 4*layout.width+1<=w<=6*layout.width
            for j,m in enumerate(path):
                modules[m] = dest[reference_translate(j,side) if delta and translated else j]
        assert len(set(modules))==len(finish.modules)
        fibers = array('i',[-1])*start.fibers
        for u,v in enumerate(modules):
            for left,right in zip(start.modules[u],finish.modules[v]):
                for f,k in zip(left,right):
                    assert fibers[f] in (-1,k)
                    fibers[f] = k
        assert -1 not in fibers and len(set(fibers))==finish.fibers
        for g,(key,mask) in enumerate(start.base):
            if g<124*gates:
                k = 124*gate_map[g//124]+g%124
            else:
                mod,j = divmod(g-124*gates,156)
                k = 124*gates+156*(modules[6*gates+mod]-6*gates)+j
            target,expected = finish.base[k]
            assert tuple(fibers[v] for v in key)==target and mask==expected
            if g%10007==0:
                for decorated in (False,True):
                    for address in (0,3,5,6):
                        a = [1+2*v+((address>>j)&1) for j,v in enumerate(key)]
                        b = [1+2*v+((address>>j)&1) for j,v in enumerate(target)]
                        for signs in product((-1,1),repeat=3):
                            if sum(x<0 for x in signs)%2==(mask>>address)&1:
                                continue
                            l,_,(p,) = print_native([tuple(x*s for x,s in zip(a,signs))],decorated)
                            r,_,(q,) = print_native([tuple(x*s for x,s in zip(b,signs))],decorated)
                            lookup = dict(zip(a,b))
                            for before,after in zip(p,q):
                                assert tuple((1 if x>0 else -1)*(lookup[abs(x)] if abs(x)<l else r+abs(x)-l)
                                             for x in before)==after
                            counts['native signed clauses compared'] += len(p)
        counts['checked ordered groups'] += len(start.base)
        counts['checked fiber images'] += len(fibers)
    q = 12*layout.run
    def colors(links):
        return {tuple(sorted((u,v))):c for u,v,c in links(q)}
    def mismatches(table):
        return sum(c!=table[tuple(sorted((reference_translate(u,q),reference_translate(v,q))))]
                   for (u,v),c in table.items())
    assert mismatches(colors(translated_links))==0
    counts['default third-wire color mismatches'] = mismatches(colors(colored_links))
    assert counts['default third-wire color mismatches']>0
    return dict(counts)


if __name__=='__main__':
    print('Two low address wires and the third-wire half-rows',scheduled_ports(),flush=True)
    print('Same-matrix old clauses, unsigned triples, and exact NO loss',same_matrix(),flush=True)
    print('Protected charges on unswitched local graphs',local_protection(),flush=True)
    print('Actual quotient graphs and small-set boundaries',physical_backgrounds(),flush=True)
    print('Parity supports, affine pin projections, nontrivial pins',consequence_spaces(),flush=True)
    print('Exact physical coordinate actions on the complete common-matrix fixture',full_native(),flush=True)
