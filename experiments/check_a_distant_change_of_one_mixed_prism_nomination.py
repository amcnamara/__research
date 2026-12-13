"""Independent exact joins on the 24-cell mixed graph with stretched wires.

Use the original color addresses. The order uses only the fixed base graph and
the order of the six-cell chains, without access to the hidden terminal states.
"""
import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import extend, probe, split
from rotation_covers_for_exchanged_latin_prism_colors import recover
from shared_color_completions_at_the_prism_marker import SharedColorTable


def joined(triples,base,lengths):
    table = SharedColorTable(triples,1)
    graph = base.graph()
    indices = iter(range(len(graph),len(triples)//9))
    shapes = {}
    for edge,t in zip(base.links,lengths,strict=True):
        (u,_),(v,_) = edge
        shapes[u,v] = tuple(next(indices) for _ in range(6*t))
        shapes[v,u] = shapes[u,v][::-1]
    assert next(indices,None) is None
    def atom(i):
        return table.table(range(9*i,9*i+9))
    done = set()
    current = table.table(())
    high = 0
    while len(done)<len(graph):
        i = min(set(graph)-done,key=lambda i:(-len(done.intersection(graph[i])),i))
        piece = atom(i)
        for j in sorted(set(graph[i])-done):
            chain = table.table(())
            for k in shapes[i,j]:
                chain = table.merge(chain,atom(k))
                high = max(high,len(chain.counts))
            piece = table.merge(piece,chain)
        current = table.merge(current,piece)
        high = max(high,len(current.counts))
        done.add(i)
    assert current.edges==table.full and not current.boundary
    counts = current.total()
    for b,size in enumerate(counts):
        if size:
            for rank in (0,size-1):
                selected = table.unrank(current,b,rank)
                assert int(1 in selected)==b and len(selected)==len(triples)//3
                assert all(len({triples[e][j] for e in selected})==len(selected) for j in range(3))
    return counts,table.peak,high


def fixed(t,enabled):
    base = probe(enabled)
    lengths = [t]*36
    lengths[base.links.index(((0,1),(4,2)))] = 3*t
    net,lift,bits = extend(base,lengths)
    graph = net.graph()
    modes = sorted((w for _,w in base.states()),key=lambda row:-row[0])
    assert [bits(w) for w in modes]==([63*t,64*t,63*t] if enabled else [63*t])
    triples,labels = net.emit(lift(modes[0]))
    # Measure the actual unordered recovered rotation types and physical labels.
    cells,ports = recover(triples)
    h = nx.Graph(list(ports.values()))
    assert nx.is_bipartite(h) and h.size()==len(ports)
    home = {}
    for i,states in enumerate(cells):
        block, = {e//9 for opt in states for e in opt.labels}
        home[block] = i
    distance = nx.shortest_path_length(h,home[0],home[20])
    assert distance==nx.shortest_path_length(base.graph(),0,20)*(4*t+1)
    c,width,high = joined(triples,base,lengths)
    assert c==(1<<(63*t),((1<<t)+1)<<(63*t) if enabled else 0)
    # Dictate the exact successor check only at lengths whose full service
    # validation remains small. The independent address join runs throughout.
    program = split(triples,labels,lift(modes[0])).program if t<=1 else None
    print("t, cells, mark distance, address width, maximum, counts after division",
          t,len(cells),distance,width,high,[v>>(63*t) for v in c],flush=True)
    return triples,program


def compare(t):
    a,pa = fixed(t,True)
    b,pb = fixed(t,False)
    assert len(a)==len(b) and sum(u!=v for u,v in zip(a,b))==2
    if pa is not None:
        assert pa.default==pb.default
        changes = [i for i,(x,y) in enumerate(zip(pa.successor,pb.successor)) if x!=y]
        print("changed slots",changes)
        assert len(changes)==4


if __name__=="__main__":
    for t in (0,1,3,7):
        compare(t)
