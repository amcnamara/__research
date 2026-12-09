"""Recover both signed SAT words across the 32nd and 33rd runs on side twenty."""

from hashlib import sha256
from itertools import combinations

import numpy as np

from check_nine_constant_runs_for_a_side_four_hall_witness import certified_selector, children
from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork, PermissionHost, cubic_rows
from graphic_nullity_gates_for_bipartite_matching_witnesses import invert_sort, sorted_counts
from hall_runs_on_ordered_triangular_blocks import compile_blocks, set_bits
from packed_words_on_fixed_half_clique_permissions import packed_native_word


WEIGHTS = np.array([1, 2, 4], dtype=np.uint8)


class OriginalRows:
    """Number the original private panels and cycles; compare their signed clauses in batches."""

    def __init__(self, vertices):
        network = CliqueNetwork(vertices, vertices//2)
        source, _, representatives = cubic_rows(network.rows)
        ports = np.array(source, dtype=np.int32)
        size = len(ports)
        ring = np.empty((size,6), dtype=np.int32)
        ring[:,::2] = np.abs(ports).max()+1+np.arange(3*size,dtype=np.int32).reshape(-1,3)
        ring[:,1::2] = ports
        windows = (np.arange(6)[:,None]+np.arange(3))%6
        panels = ring[:,windows].reshape(-1,3)
        self.flips = (panels<0) @ WEIGHTS
        owners, first, inverse, counts = np.unique(np.abs(panels).ravel(), return_index=True,
                                                    return_inverse=True, return_counts=True)
        order = np.argsort(first)
        ordinal = np.empty(len(order),dtype=np.int32)
        ordinal[order] = np.arange(len(order),dtype=np.int32)
        display = ordinal[inverse]
        counts = counts[order].astype(np.int32)
        assert np.all(counts>=3) and np.all(counts%3==0)
        self.first = panels.size
        self.reps = 3*len(order)
        assert (self.first,self.reps)==(18*size,12*size)
        # Stable occurrence order is the physical cycle order within each original owner.
        sites = np.argsort(display,kind='stable').astype(np.int32)+1
        owner = np.repeat(np.arange(len(order),dtype=np.int32),counts)
        offsets = np.cumsum(counts,dtype=np.int32)-counts
        pos = np.arange(self.first,dtype=np.int32)-offsets[owner]
        group = 3*owner+pos%3
        length = np.repeat(counts//3+1,3)
        start = np.cumsum(length,dtype=np.int32)-length
        self.cycle = np.empty(self.first+self.reps,dtype=np.int32)
        self.cycle[start] = self.first+np.arange(1,self.reps+1,dtype=np.int32)
        self.cycle[start[group]+1+pos//3] = sites
        self.follow = np.roll(self.cycle,-1)
        self.follow[start+length-1] = self.cycle[start]
        slots = [representatives[w] for w in network.edge_bits]
        self.permissions = first[np.searchsorted(owners,slots)]+1
        self.end = 2*len(self.cycle)
        self.rows = 5*len(panels)+6*len(order)+len(self.cycle)+7*(len(self.cycle)//3)+8*len(slots)

    def costs(self,bits,permissions):
        if len(permissions)!=len(self.permissions) or len(bits)!=1+self.end+3*len(permissions):
            raise ValueError('wrong word or permission length')
        section = bits[1:1+self.first].reshape(-1,3)@WEIGHTS
        signs = section^self.flips
        first = sum(np.count_nonzero(signs==mask) for mask in (0,3,5,6,7))
        reps = bits[1+self.first:1+self.first+self.reps].reshape(-1,3)@WEIGHTS
        equality = sum(np.count_nonzero(reps==mask) for mask in range(1,7))
        guards = bits[len(self.cycle)+1:self.end+1]
        cycle = np.count_nonzero(bits[self.cycle] & (1^bits[self.follow]) & (1^guards))
        guard_words = guards.reshape(-1,3)@WEIGHTS
        pads = sum(np.count_nonzero(guard_words==mask) for mask in range(1,8))
        private = bits[self.end+1:].reshape(-1,3)
        pad_words = private@WEIGHTS
        tail = sum(np.count_nonzero(pad_words==mask) for mask in range(1,8))
        tail += np.count_nonzero(bits[self.permissions] & (1^private[:,1]) &
                                 (1^private[:,0]^permissions))
        return tuple(map(int,(first,equality,cycle,pads,tail)))


def compare_complete_small_print():
    host = PermissionHost(4,2)
    rows = OriginalRows(4)
    rng = np.random.default_rng(84473)
    for _ in range(12):
        perms = rng.integers(0,2,len(host.permissions),dtype=np.uint8)
        printed = np.array([*host.clauses,*host.printed_permissions(perms)],dtype=np.int32)
        bits = rng.integers(0,2,1+rows.end+3*len(perms),dtype=np.uint8)
        assert rows.rows == len(printed) and np.array_equal(rows.permissions,host.permissions)
        assert sum(rows.costs(bits,perms)) == np.count_nonzero(~np.any(bits[np.abs(printed)]^(printed<0),axis=1).astype(bool))
    print('Random arbitrary complete physical small words and signed clauses per word',12, rows.rows, flush=True)


def enabled_edges(blocks):
    def present(i,j):
        if j>=40:
            return False
        if j<20 or i>=20:
            return True
        row, col = i//4, (j-20)//4
        return row>col or (row==col and (blocks[row]>>(4*(i%4)+(j%4)))&1)
    return np.array([present(i,j) for i,j in combinations(range(42),2)],dtype=np.uint8)


def threshold_transition():
    allowed = (0xffff,)+(0xf777,)*4
    selected, rank = certified_selector()
    circuit, outputs = compile_blocks(allowed,selected,rank)
    original = len(circuit.ops)
    _, tape = sorted_counts(circuit,outputs)
    signed = invert_sort(circuit,tape,[circuit.zero]*21+[circuit.one]*19)
    live = circuit.fold(14,outputs,0)
    signed = [circuit.both(w,live) for w in signed]
    chain = [allowed]
    for i in range(len(allowed)):
        while chain[-1][i]:
            g = chain[-1][i]
            options = sorted(children(g),reverse=True)
            if rank[g]>1:
                h = next(h for h in options if rank[h]>0 and rank[g]==rank[h]+(selected[g]!=selected[h]))
            else:
                h = options[0]
            chain.append((*chain[-1][:i],h,*chain[-1][i+1:]))
    # These two siblings have the same downstream rank. Only one deletion
    # actually destroys the preceding named clique.
    sibling = (0,0,0,0,0xe776)
    assert rank[0xe776]==rank[0xf774]==rank[0xf776]-1
    samples = [*chain,sibling]
    inputs = [sum(((graph[b]>>e)&1)<<j for j,graph in enumerate(samples))
              for b,mask in enumerate(allowed) for e in set_bits(mask)]
    vals = circuit.evaluate(inputs,(1<<len(samples))-1)
    def read(wires,j):
        return sum(((vals[w]>>j)&1)<<i for i,w in enumerate(wires))
    named = []
    for j,blocks in enumerate(samples):
        word = read(outputs,j)
        named.append(word)
        if word:
            assert word.bit_count()==21 and read(signed,j)==((1<<40)-1)^word
            half = tuple(set_bits(word))
            graph = dict(zip(combinations(range(42),2),enabled_edges(blocks),strict=True))
            assert all(graph[e] for e in combinations(half,2))
        else:
            assert read(signed,j)==0 and all(selected[mask]==0 for mask in blocks)
    starts = [j for j,w in enumerate(named[:len(chain)]) if w and (j==0 or named[j-1]!=w)]
    assert len(chain)==69 and len(starts)==37 and len(circuit.inversions)==6
    index = starts[32]
    print('Actual gate entries, dual-rail entries, NOTs, chain inputs and runs',
          original,len(circuit.ops),len(circuit.inversions),len(chain),len(starts),flush=True)
    assert chain[index-1][-1]==0xf776 and chain[index][-1]==0xf774
    assert named[-1]!=named[index-1]
    return [(chain[j],named[j]) for j in (index-1,index)]+[(sibling,named[-1])]


def original_words():
    records = threshold_transition()
    layout = OriginalRows(42)
    previous = None
    edges = tuple(combinations(range(42),2))
    initial_permissions = enabled_edges(records[0][0])
    for position,(blocks,w) in enumerate(records):
        run = 32 if position==0 else 33
        allowed = enabled_edges(blocks)
        denied = {e for e,enabled in zip(combinations(range(42),2),allowed,strict=True) if not enabled}
        word,rows,grouped = packed_native_word(42,set_bits(w),denied)
        bits = np.zeros(word.sites+1,dtype=np.uint8)
        payload = word.first+word.reps
        bits[1:1+8*len(payload)] = np.unpackbits(np.frombuffer(payload,dtype=np.uint8),bitorder='little')
        cost = layout.costs(bits,allowed)
        assert rows==layout.rows and grouped==sum(cost)==0
        if previous is not None:
            cross = layout.costs(previous,allowed)
            assert sum(cross)==cross[-1]==position-1
            edited, = np.flatnonzero(initial_permissions!=allowed)
            assert edges[edited]==((16,37) if position==1 else (19,36))
            print('Preceding word on child, toggled edge and one-based raw clause',
                  cross,edges[edited],layout.rows-8*(len(edges)-edited-1),flush=True)
        print('Run, block masks, named membership, physical bits, actual clauses, SHA256 of uint8 bits including zero',
              run,tuple(map(hex,blocks)),hex(w),word.sites,rows,sha256(bits.tobytes()).hexdigest(),flush=True)
        if position==0:
            previous = bits


if __name__ == '__main__':
    compare_complete_small_print()
    original_words()
