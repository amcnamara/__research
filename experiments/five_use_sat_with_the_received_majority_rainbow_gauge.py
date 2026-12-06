"""Fixed cyclic signed phases on the observed majority gauge, with exactly five uses after padding."""

from collections import defaultdict, deque
from dataclasses import dataclass
from functools import cache
from itertools import product

from compiling_cubic_exact_one_to_signed_rainbow_sat import COLORS, comparison_template
from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import interface_cycle


PORT = tuple((a,b) for a,b in product(COLORS,repeat=2) if a!=b)


def shifted(u,d):
    return tuple((x+d)%3 for x in u)


def decoded_role(bits):
    roles = set()
    for t,c in product((0,1),COLORS):
        if all((a[t]!=c or bit) and ((a[t]-1)%3!=c or not bit)
               for a,bit in zip(PORT,bits,strict=True)):
            roles.add(t)
    assert len(roles)<=1
    return next(iter(roles),0)


@dataclass
class FixedBlock:
    phases: tuple
    rows: tuple
    root_names: dict
    tasks: dict


@cache
def fixed_block():
    graph=comparison_template(3)
    phases=list(graph.vertices)
    root_names={u:i for i,u in enumerate(graph.vertices,1)}
    rows=[]
    tasks=defaultdict(list)
    def new_at(u):
        phases.append(u)
        return len(phases)
    def typed_signal(u,positive):
        return new_at(u) if positive else -new_at(shifted(u,1))

    for u in graph.vertices:
        v,w=shifted(u,1),shifted(u,-1)
        if u==min(u,v,w):
            row=tuple(root_names[x] for x in (u,v,w))
            rows.extend((row,tuple(-lit for lit in row)))

    # These 36 local names stand for six-site banks shared in pairs.
    for j,side in product(COLORS,(0,1)):
        for a in PORT:
            u=tuple(a[int(k==j)] for k in COLORS)
            site=new_at(u)
            tasks[u].append(site)
            tasks[shifted(u,-1)].append(-site)

    for u,v in graph.edges:
        w=tuple(3-a-b for a,b in zip(u,v))
        if w<=v or v in (shifted(u,1),shifted(u,-1)):
            continue
        for directions in product((-1,1),repeat=3):
            test=[]
            for x,d in zip((u,v,w),directions,strict=True):
                # The OR literal has color x. If the actual selected vertex of
                # its diagonal orbit is x+d, the opposite literal is forced.
                flag=typed_signal(x,d==-1)
                test.append(flag)
                tasks[shifted(x,d)].append(-flag)
            rows.append(tuple(test))

    for u in graph.vertices:
        x=root_names[u]
        y=-root_names[shifted(u,1)]
        a,b=typed_signal(u,True),typed_signal(u,False)
        rows.extend(((-x,-y,a),(-a,-y,b)))
        positive=deque([a])
        negative=deque([b]*4)
        def guard(output):
            rows.append((-positive.popleft(),-negative.popleft(),output))
        # After each batch both pools have one more available guard than before.
        total=len(tasks[u])
        for _ in range(total-2):
            for is_positive in (True,True,False):
                sig=typed_signal(u,is_positive)
                guard(sig)
                if is_positive:
                    positive.extend([sig]*2)
                else:
                    negative.extend([sig]*4)
        last=typed_signal(u,True)
        guard(last)
        positive.extend([last]*2)
        assert len(positive)==total and len(negative)==total+1
        for output in tasks[u]:
            guard(output)
    return FixedBlock(tuple(phases),tuple(rows),root_names,dict(tasks))


@dataclass
class FixedPrint:
    source: tuple
    names: tuple
    interfaces: dict

    def rows(self):
        blocks=fixed_block().rows
        for mapping in self.names:
            for row in blocks:
                yield tuple(mapping[abs(x)-1]*(1 if x>0 else -1) for x in row)

    def phases(self, source_bits):
        result={}
        block=fixed_block()
        for row,mapping in zip(self.source,self.names,strict=True):
            k,=[i for i,v in enumerate(row) if source_bits[v]]
            for name,colors in zip(mapping,block.phases,strict=True):
                assert result.setdefault(name,colors[k])==colors[k]
        return result

    def decode(self, word):
        return {v:int(sum(decoded_role(tuple(word[x] for x in bank)) for bank in banks)>=2)
                for v,banks in self.interfaces.items()}


def compile_fixed(source):
    source,selected,interfaces,start=interface_cycle(source,6)
    count=len(fixed_block().phases)
    mappings=[]
    for i,_ in enumerate(source):
        mappings.append((*range(start,start+27),*(p for j in COLORS for p in selected[i,j]),
                         *range(start+27,start+count-36)))
        start+=count-36
    return FixedPrint(source,tuple(mappings),interfaces)
