"""Minimum per-list deletions allowing a bitwise comparison of two canonical SAT catalogues."""
from globally_sorted_sat_witnesses import canonical
from hamming_weight_census_on_distinct_signed_sat_rows import saturated_rows
from sat_witness_inversions_on_permissions_and_binary_addresses import write_fields


def encoded_catalogue(n,word):
    rows = canonical(saturated_rows(n,word))
    return rows,[write_fields([row],n.bit_length()) for row in rows]


def compare_catalogues(n,source,target,*,trace=False):
    first,left = encoded_catalogue(n,source)
    second,right = encoded_catalogue(n,target)
    length = len(left)
    full = (1 << length)-1
    width = 3*(n.bit_length()+1)
    packed = [bytearray((length+7)//8) for _ in range(width)]
    for j,value in enumerate(right):
        while value:
            bit = value & -value
            packed[bit.bit_length()-1][j//8] |= 1 << (j%8)
            value -= bit
    masks = [int.from_bytes(b,'little') for b in packed]
    history = [0] if trace else None
    increments = 0
    for value in left:
        matches = full
        while value:
            bit = value & -value
            matches &= masks[bit.bit_length()-1]
            value -= bit
        top = increments | matches
        increments = top & ~(top-((increments << 1) | 1))
        if trace:
            history.append(increments)
    omissions = length-increments.bit_count()
    if not trace:
        return omissions

    i=j=length
    chosen=[]
    while i and j:
        bit=1 << (j-1)
        if not history[i]&bit:
            j-=1
            continue
        prefix=(bit<<1)-1
        current=(history[i]&prefix).bit_count()
        if (history[i-1]&prefix).bit_count()==current:
            i-=1
            continue
        assert left[i-1] & right[j-1] == left[i-1]
        chosen.append((i-1,j-1))
        i-=1
        j-=1
    chosen.reverse()
    assert len(chosen)==length-omissions
    return omissions,[first[i] for i,j in chosen],[second[j] for i,j in chosen]


def row_mark(row,period=2):
    return row[1]<0 and (abs(row[2]) & (period-1))==period-1


def lag_value(rows,period=2):
    marks = [row_mark(row,period) for row in rows]
    return sum(a and b for a,b in zip(marks,marks[period:]))


def site_weights(n,period=2):
    # Count starts in the marked residue class whose partner remains in the group.
    eligible = 0
    result = [0]*n
    for j in range(n,0,-1):
        result[j-1] = (j-1)*eligible
        if j<=n-period and (j & (period-1))==period-1:
            eligible+=1
    return result


def rank_interval(n,r,height=None):
    from math import isqrt
    if r<0 or n<3:
        raise ValueError("invalid name or deletion count")
    weights = site_weights(n)
    height = max(1,isqrt(n*(n+r))) if height is None else height
    if height<1:
        raise ValueError("height must be a positive integer")
    total = sum(weights)
    charged = [max(height,w) for w in weights]
    low=max(0,total-2*r)//height
    boundary=n-2 if n%2 else 0
    high=(sum(charged)+boundary+r)//height
    return height,charged,low,high


def paid_lookup(circuit,counts,other_counts,start,end):
    """One shared binary rank search, followed by all positive leave-one-out tests."""
    intervals=[(start,end+1,circuit.gate(1,()))]
    while any(b-a>1 for a,b,_ in intervals):
        gate=circuit.fold(14,(circuit.gate(8,(flag,counts((a+b)//2)))
                              for a,b,flag in intervals if b-a>1),0)
        below=circuit.gate(1,(gate,))
        children=[]
        for a,b,flag in intervals:
            if b-a==1:
                children.append((a,b,flag))
            else:
                mid=(a+b)//2
                children.extend(((a,mid,circuit.gate(8,(flag,below))),
                                 (mid,b,circuit.gate(8,(flag,gate)))))
        intervals=children
    return [circuit.fold(14,(circuit.gate(8,(flag,threshold(a))) for a,_,flag in intervals),0)
            for threshold in other_counts]


def growth_circuit(n,r,height=None):
    from globally_sorted_sat_witnesses import OrderedFields
    from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds
    from optimal_positive_address_cuts_on_dense_sat_lists import site_radius, simple_zero_wire

    rules=[site_radius(n,j) for j in range(1,n+1)]
    if r<0 or r>=min(radius for _,radius in rules):
        raise ValueError("positive complemented observations exceed their certified radius")
    data=OrderedFields(n,r)
    circuit=data.circuit
    inverse_bits=[simple_zero_wire(circuit,n,data.rows,j,kind,radius)
                  for j,(kind,radius) in enumerate(rules,1)]
    flags=[circuit.gate(8,(data.sign(i,1),data.start(i,2)))
           for i in range(data.rows)]
    pairs=[circuit.gate(8,(a,b)) for a,b in zip(flags,flags[2:])]
    height,charged,low,high=rank_interval(n,r,height)
    zero=circuit.gate(0,())

    def thresholds_without(omit):
        wires=list(pairs)
        for j,(weight,wire) in enumerate(zip(charged,inverse_bits)):
            if j!=omit:
                wires.extend([wire]*weight)
        table=sorted_thresholds(circuit,wires)
        return lambda rank: table[rank*height] if rank*height<len(table) else zero

    all_counts=thresholds_without(None)
    others=[thresholds_without(j) for j in range(n)]
    return circuit,paid_lookup(circuit,all_counts,others,low,high)
