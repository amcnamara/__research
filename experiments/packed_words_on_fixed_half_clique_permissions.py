"""Construct the original numbered word in packed form, retaining its constant-zero suffix."""

from math import comb

import numpy as np

from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork, best_inside
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from pinned_gate_sign_cnf import zero_pad_rows
from signed_exact_cover_component_prints import packet


def literal_loss(rows,fields):
    return sum(not any(bool(fields[abs(v)])!=(v<0) for v in r) for r in rows)


class PackedBits:
    def __init__(self):
        self.data = bytearray()
        self.pending = np.empty(0,dtype=np.uint8)

    def append(self,bits):
        bits = np.asarray(bits,dtype=np.uint8).reshape(-1)
        if self.pending.size:
            bits = np.concatenate((self.pending,bits))
        length = len(bits)//8*8
        self.data.extend(np.packbits(bits[:length],bitorder="little").tobytes())
        self.pending = bits[length:].copy()


class NativeWord:
    def __init__(self,first,reps,sites):
        assert first.pending.size==0 and reps.pending.size==0
        self.first = first.data
        self.reps = reps.data
        self.sites = sites

    def __getitem__(self,site):
        if not 0<=site<=self.sites:
            raise IndexError("physical site outside word")
        if site==0:
            return 0
        index,shift = divmod(site-1,8)
        if index<len(self.first):
            return self.first[index]>>shift&1
        index -= len(self.first)
        return self.reps[index]>>shift&1 if index<len(self.reps) else 0


def field_tables():
    first,reps,private,losses = [],[],[],[]
    for code in range(64):
        signs,values = divmod(code,8)
        field = tuple((values>>i)&1 for i in range(3))
        positive = tuple(((values^signs)>>i)&1 for i in range(3))
        inside = best_inside(positive)
        ring = tuple(x for pair in zip(inside,field) for x in pair)
        spin = tuple(x for j in range(3) for x in (0,signs>>j&1))
        panel = [ring[(i+j)%6] for i in range(6) for j in range(3)]
        total = 0
        for i in range(6):
            flag = sum(spin[(i+j)%6]<<j for j in range(3))
            total += literal_loss(packet((1,2,3),(1,),flag),[0,*panel[3*i:3*i+3]])
        first.append(panel)
        reps.append(np.repeat(ring,3))
        private.append(np.repeat((*inside,field[2]),3))
        losses.append(total)
    return tuple(np.array(x,dtype=np.uint8) for x in (first,reps,private,losses))


def packed_native_word(n,half,factor,*,target=None):
    """Emit all individual fields of the registered dense printer and score its grouped rows."""
    if n<4 or (target is None and n%2):
        raise ValueError("expected an even host of side at least four or an explicit clique target")
    if target is None:
        target = n//2
    half = set(half)
    network = CliqueNetwork(n,target)
    raw = np.frombuffer(network.evaluate({v+1 for v in half}),dtype=np.uint8)
    source = np.array(network.rows,dtype=np.int32)
    del network.rows,network.gates
    m = 24*len(source)
    first,reps = PackedBits(),PackedBits()
    panel,all_reps,new_reps,loss_table = field_tables()
    histogram = np.zeros(64,dtype=np.int64)
    weights = np.array([1,2,4],dtype=np.uint8)
    for start in range(0,len(source),2048):
        block = source[start:start+2048]
        keys = ((block<0)@weights)*8+raw[np.abs(block)]@weights
        histogram += 6*np.bincount(keys,minlength=64)
        first.append(np.repeat(panel[keys],6,axis=0))
        reps.append(np.repeat(all_reps[keys],6,axis=0))
    # The six copies of each occurrence have already exposed each ordinary slot.
    # Wire cycles follow the first appearance of the raw owner. A third of their
    # rows introduce a slack whose three equal representatives follow the privates.
    labels,at,counts = np.unique(np.abs(source).reshape(-1),return_index=True,return_counts=True)
    order = np.argsort(at)
    counts = counts[order].astype(np.int32)
    groups = 6*counts
    bits = np.repeat(raw[labels[order]],groups)
    new_ends = np.repeat(np.cumsum(groups,dtype=np.int32)-4*counts,groups)
    for start in range(0,len(bits),16384):
        stop = min(start+16384,len(bits))
        keys = 16+3*bits[start:stop]
        is_new = np.arange(start,stop,dtype=np.int32)<new_ends[start:stop]
        histogram += np.bincount(keys,minlength=64)
        first.append(panel[keys])
        present = (np.arange(12)<9)|is_new[:,None]
        reps.append(new_reps[keys][present])
    assert histogram.sum()==m and 8*len(first.data)==18*m and 8*len(reps.data)==12*m
    word = NativeWord(first,reps,60*m+3*comb(n,2))
    loss = int(histogram@loss_table.astype(np.int64))
    # All three representatives are repetitions of one field. Every clone is
    # emitted from its owner's value, and each guarded cycle compares equal bits.
    for b in (0,1):
        assert literal_loss(packet((1,2,3),(0,3)),[0,b,b,b])==0
        assert literal_loss(((-1,2,3),),[0,b,b,0])==0
    assert literal_loss(zero_pad_rows((1,2,3)),[0,0,0,0])==0
    for j,(a,b) in enumerate(network.edges):
        enabled = (a-1,b-1) not in factor
        both = a-1 in half and b-1 in half
        _,rows,fields = addressed_permission(n,j,enabled,both)
        assert all(word[v]==value for v,value in fields.items())
        loss += literal_loss(rows,word)
    return word,154*m+8*comb(n,2),loss
