"""Read Dense's two projected systems through a single flat signed-clause stream.

This sparse comparison uses the canonical header followed by arbitrary chunks
of literal triples. No packet boundaries, lists, signs or field rows supplied.
The private numbering follows Dense. The full syndrome entry is separate.
"""
from collections import Counter
from itertools import product

import numpy as np

from joint_cover_on_reindexed_demand_checks import basis
from relative_indexing_of_numbered_common_zero_kernels import align
from shared_integer_from_numbered_cubic_tables import Space


def ordered_hdr(chunk):
    """Both the control interval and the site interval are read from the header."""
    control, a, b = map(int, chunk[9])
    if (a,b) != (3,4) or abs(control) <= 6 or (abs(control)-6) % 133:
        raise ValueError("wrong header")
    last = abs(control)
    start = last + 1
    off = 10
    while off < len(chunk):
        if tuple(chunk[off]) != (-3,4,-start):
            return last, int(control>0), start, off
        start += 1
        off += 1
    raise ValueError("header must end before first buffer boundary")


def observations(buffers):
    """Keep just the clauses crossing from a control to the interior."""
    blocks = []
    total = 0
    for chunk in buffers:
        if not total:
            last, k, start, header = ordered_hdr(chunk)
            total += header
            chunk = chunk[header:]
        total += len(chunk)
        a = np.abs(chunk)
        select = (((a[:,0]<start) & (a[:,0]!=3)) |
                  ((a[:,1]<start) & (a[:,1]!=3)) |
                  ((a[:,2]<start) & (a[:,2]!=3)))
        select &= a.max(axis=1) >= start
        kept = chunk[select]
        if len(kept):
            blocks.append(np.take_along_axis(kept, np.argsort(abs(kept),axis=1),axis=1))
    rows = np.concatenate(blocks)
    padded = rows[:,0] == 3
    return total, last, k, rows[padded,1:], rows[~padded]


def banks(links, last):
    """Forget the orientations of whole lists, preserving every relative sign."""
    order = np.argsort(-links[:,1])
    site, leaf = links[order].T
    if not (np.all(leaf<0) and np.all(abs(site)>=6) and np.all(abs(site)<last)):
        raise ValueError("bad incidence")
    leaves = -leaf.reshape(-1,133)
    if not (np.all(np.diff(leaves, axis=1)==1) and np.all(np.diff(leaves[:,0])==264)):
        raise ValueError("unexpected private leaf numbering")
    counts = Counter()
    for row in site.reshape(-1,133):
        counts[tuple(sorted((2*abs(int(x))-1,int(x>0)) for x in row))] += 1
    groups = []
    for group, seen in counts.items():
        opposite = tuple((x,1-b) for x,b in group)
        if seen != 60 or counts[opposite] != 60:
            raise ValueError("incomplete bank")
        if group[0][1]:
            groups.append(group)
    return tuple(sorted(groups))


def tori(gates):
    """Use the two comparison clauses per real tag, with canonical private ids."""
    if not len(gates):
        return
    if not (np.all(gates[:,1]<0) and np.all(gates[:,2]>0)):
        raise ValueError("bad shift")
    gates = gates[np.lexsort((-gates[:,1],gates[:,2]))]
    # Within one packet, shifted tags are consecutive triples or quintets
    # separated by three prefix variables. Across packets the new edge
    # alphabets come before the first shifted alphabet.
    cuts = np.flatnonzero(np.diff(gates[:,2]) > 4) + 1
    for packet in np.split(gates, cuts):
        q = 5 if np.any(np.diff(packet[:,2])==4) else 3
        stride = 8 if q==5 else 3
        cells = packet.reshape(-1,q,2,3)
        if not 2 <= len(cells) <= 50:
            raise ValueError("bad packet size")
        signal = cells[:,0,0,0]
        # Sorted by S_i, then X. S_i pairs X_i and X_(i+1), cyclically.
        a = np.arange(q)
        x = -cells[:,0,0,1]
        y = cells[0,0,0,2] + stride*np.arange(len(signal))
        expected = np.zeros_like(cells)
        for k in range(2):
            idx = (a+k) % q
            half = k ^ (a==q-1).astype(int)
            expected[:,a,half,0] = (1-2*k)*signal[:,None]
            expected[:,a,half,1] = -(x[:,None]+idx)
            expected[:,a,half,2] = y[:,None]+a
        if not np.array_equal(cells, expected):
            raise ValueError("signed cycle mismatch")
        yield q, tuple(map(int,signal))


def projected(packets, last, k, mark, ids):
    bases = {q:Space(q, retain=ids) for q in (3,5)}
    for q, signal in packets:
        row = {():0}
        for u in signal:
            i = abs(u)
            if i in (1,last):
                row[()] += (mark if i==1 else k) ^ int(u<0)
            else:
                t = (2*i-1,)
                row[t] = row.get(t,0)+(1 if u>0 else -1)
                row[()] += int(u<0)
        bases[q].add(row)
    return {q:p.on(ids) for q,p in bases.items()}


def from_clauses(buffers, stats):
    count, last, k, links, gates = observations(buffers)
    groups = banks(links,last)
    ids = tuple(range(11,2*last-1,2))
    packets = tuple(tori(gates))
    stats.update(clauses=count, links=len(links), shifts=len(gates)//2,
                 packets=len(packets), sites=len(ids))
    return tuple(align(projected(packets,last,k,b,ids), ids, groups) for b in (0,1))


def extreme(chart, cap):
    """Try d+1 in {-1,1} by enumerating the smaller affine coset.

    A limit overrun declines. Failure to find endpoints makes no general
    rejection, since a non-extreme placement can still be legal.
    """
    n = len(chart.groups)
    choices = []
    for q in (3,5):
        cols = [(*r,b) for r,b in zip(chart.checks[q],chart.constants[q],strict=True)]
        full = list(basis(q,cols,n+1))
        pivot = next((j for j,t in enumerate(full) if t[-1]),None)
        if pivot is None:
            return None
        target = full.pop(pivot)
        origin = tuple((t * pow(target[-1],-1,q)) % q for t in target[:-1])
        directions = [tuple((t-v[-1]*z)%q for t,z in zip(v[:-1],origin,strict=True))
                      for v in full]
        choices.append((q**len(full),q,origin,directions))
    price, q, origin, directions = min(choices)
    if price>cap:
        raise OverflowError("coset enumeration cap")
    for factors in product(range(q),repeat=len(directions)):
        trial = list(origin)
        for t,v in zip(factors,directions,strict=True):
            if t:
                trial = [(x+t*y)%q for x,y in zip(trial,v,strict=True)]
        if not all(z in (1,q-1) for z in trial):
            continue
        other = 8-q
        signs = tuple(1 if z==1 else -1 for z in trial)
        if all(not (c+sum(x*y for x,y in zip(row,signs,strict=True))) % other
               for row,c in zip(chart.checks[other],chart.constants[other],strict=True)):
            return tuple(0 if x==1 else 13 for x in signs)
    return None
