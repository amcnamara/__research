"""Check signed operator sectors using entire indexed stars and unsigned scalar countercontrols."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

from agreement_on_public_pauli_labelled_stars import uniform_axis_mass
from check_full_parity_obstructions_on_signed_stars import folded_operator_certificates
from public_pauli_labels_on_folded_sat_stars import IndexedPauliLift
from rounding_named_pauli_clause_measurements import multiply, symplectic, y_count


def fitting_scalar_constraints(lift):
    """Eliminate the distinct pivot in each refined star before inserting its exterior equations."""
    basis = {}
    inconsistent = False
    assigned_rows = 0
    for block in range(len(lift.pivots)):
        for address in range(lift.repeats):
            rows = lift.star(block, address)
            equations = []
            for p,x,y in rows:
                rhs = 1 ^ (p < 0) ^ (x < 0) ^ (y < 0)
                equations.append((1 << abs(x)) ^ (1 << abs(y)) ^ rhs)
            for equation in equations[1:]:
                value = equation ^ equations[0]
                while value > 1:
                    pivot = value.bit_length() - 1
                    if pivot not in basis:
                        basis[pivot] = value
                        break
                    value ^= basis[pivot]
                inconsistent |= value == 1
            assigned_rows += len(rows)
    return not inconsistent, len(basis), assigned_rows


def signed_product(left, right, width):
    axis, sign = left
    other, phase = right
    shift = multiply(axis,other,width)
    assert shift % 2 == 0
    return axis ^ other, sign ^ phase ^ (shift // 2)


def add_spectator(label, raw, width, transpose):
    # First two old endpoints share X, and the other two share Z on a free qubit.
    # Within-row relations hold although the two spectator measurements anticommute.
    axis, sign = label
    d = 1 << width
    x, z = divmod(axis,d)
    sx = int(raw in (3,4))
    sz = int(raw in (5,6))
    phase = sign ^ (transpose * (y_count(axis,width) % 2))
    return ((2*x+sx)*(2*d)+2*z+sz, phase)


def complete_named_families():
    old = [(1,3,4),(-1,5,6),(2,3,4),(-2,5,-6)]
    old_consistent = old[:-1]+[(-2,5,6)]
    feasibility = []
    products = 0
    direction_counts = Counter()
    for width in (1,2):
        for index,base in enumerate((old,old_consistent)):
            lift = IndexedPauliLift(base,width)
            feasible,rank,entries = fitting_scalar_constraints(lift)
            assert feasible == (width == 1 or index == 1)
            feasibility.append((width,index,feasible,rank,entries))
            if index == 1:
                # A representation ignoring every signed label solves the old right-hand sides.
                old_bits = {1:0,2:0,3:0,4:1,5:0,6:0}
                assert all(sum(old_bits[abs(v)] ^ (v<0) for v in row)%2 for row in base)
                continue
            # Use every possible signed pivot and one signed row digit. Sweep the channels
            # of the two-row pivot independently in the feasibility check above.
            radix = lift.radix
            for block,pivot_digit,row_digit in product(range(2),range(radix),range(radix)):
                address = pivot_digit + (radix+radix**2)*row_digit
                for row in lift.star(block,address):
                    records = [lift.named_site(abs(v)) for v in row]
                    for transposition in (0,1):
                        ops = [add_spectator(label,raw,width,transposition) for raw,label in records]
                        assert all(not symplectic(a[0],b[0],width+1) for a,b in combinations(ops,2))
                        result = signed_product(signed_product(ops[0],ops[1],width+1),ops[2],width+1)
                        assert result == (0,1^sum(v<0 for v in row)%2)
                        for (raw,label),op in zip(records,ops):
                            constant = add_spectator((0,0),raw,width,transposition)
                            recovered = signed_product(constant,op,width+1)
                            assert recovered == add_spectator(label,1,width,transposition)
                        products += 1
                    if width == 2:
                        for raw,label in records:
                            direction_counts[raw,label[0]] += 1
    return feasibility,products,direction_counts


def sign_and_square_controls():
    # On two qubits enumerate all axis-only sign functions at identity sign fixed.
    d = 4
    lines = {sum(1 << p for p in (x,y,x^y)) for x,y in combinations(range(1,16),2)
             if not symplectic(x,y,2)}
    admitted = {mask << 1 for mask in range(1<<15)
                if all(((mask << 1)&line).bit_count()%2 == 0 for line in lines)}
    predicted = {
        sum((symplectic(a,axis,2)^(t*(y_count(axis,2)%2))) << axis for axis in range(d*d))
        for a,t in product(range(d*d),range(2))
    }
    assert admitted == predicted and len(admitted) == 32
    square_products = 0
    for width in (2,3,4):
        plane = [(1 << i,1 << (i+width),(1 << i)|(1 << (i+width))) for i in range(width)]
        for i,j in combinations(range(width),2):
            for p,r in combinations(plane[i],2):
                for q,s in combinations(plane[j],2):
                    axis,phase = signed_product((p^q,0),(r^s,0),width)
                    alt,other = signed_product((p^s,0),(r^q,0),width)
                    assert axis == alt == p^q^r^s and phase^other == 1
                    square_products += 1
    return len(admitted),square_products


def spectator_comparison(direction_counts):
    # Reconstruct the ordinary effect from actual old pivot, endpoint and axis weights.
    # Take different X/Z spectator conventions on the three devices, and compare every
    # matrix entry as an operator on the eight spectator coordinates.
    import numpy as np
    from functools import reduce
    from agreement_on_public_pauli_labelled_stars import mixed_pair_success

    width,d = 2,4
    u = uniform_axis_mass(d,"ordinary")
    identity = np.eye(2)
    x = np.array([[0,1],[1,0]])
    z = np.diag([1,-1])
    spectator = [
        [identity,x,z],
        [identity,z,x],
        [identity,-x,z],
    ]
    def pauli(axis):
        a,b = divmod(axis,d)
        mat = np.zeros((d,d),dtype=complex)
        for old in range(d):
            mat[old^a,old] = (1j**y_count(axis,width)) * (-1)**((b&old).bit_count())
        return mat
    def slots(i,j,first,second,unit):
        return reduce(np.kron,[first if k==i else second if k==j else unit for k in range(3)])
    types = Counter()
    for (raw,axis),count in direction_counts.items():
        types[(0 if raw<=2 else 1 if raw<=4 else 2),axis] += count
    total = sum(types.values())
    # All contributions have denominator 6*total. Pauli-pair products here are real.
    tested = 0
    sum_effect = np.zeros((8*d**3,8*d**3))
    for i,j in combinations(range(3),2):
        physical = np.kron(np.eye(d**3), np.eye(8))*total
        clean = np.eye(d**3)*total
        for (kind,axis),mult in types.items():
            matrix = pauli(axis)
            op = slots(i,j,matrix,matrix.T if j==2 else matrix,np.eye(d)).real
            aux = slots(i,j,spectator[i][kind],spectator[j][kind],identity)
            physical += mult*np.kron(op,aux)
            clean += mult*op
        blocks = physical.reshape(d**3,8,d**3,8)
        assert clean.min() >= 0
        for row,col in product(range(d**3),repeat=2):
            block = blocks[row,:,col,:]
            # An integer symmetric block obeys ||B||<=s iff sI+B,sI-B are PSD.
            # Nonzero blocks have dimension eight. Report all numerical eigenvalues
            # against the independent exact integer bound; zero blocks are checked exactly.
            cap = clean[row,col]
            if cap:
                eig = np.linalg.eigvalsh(block)
                assert max(abs(eig)) <= cap + 1e-8
            else:
                assert not block.any()
            tested += 1
        sum_effect += physical
    maximum = np.linalg.eigvalsh(sum_effect/(6*total))[-1]
    assert maximum < float(mixed_pair_success(d,u))-0.001
    return tested,float(maximum)


def private_mask_elimination():
    """Enumerate anchored paths in a nonabelian group of signed permutation matrices."""
    from check_sat_loss_at_five_row_junctions import print_native

    group = [tuple(sign*v for sign,v in zip(signs,order))
             for order in permutations(range(1,5)) for signs in product((1,-1),repeat=4)]
    index = {v:i for i,v in enumerate(group)}
    mult = [[index[tuple((1 if v>0 else -1)*left[abs(v)-1] for v in right)]
             for right in group] for left in group]
    minus = [index[tuple(-v for v in m)] for m in group]
    unit = index[(1,2,3,4)]
    inv = [i for i in range(len(group)) if mult[i][i] == unit]
    def commute(a,b):
        return mult[a][b] == mult[b][a]
    central = {a:[b for b in inv if commute(a,b)] for a in inv}
    examples = []
    prefixes = 0
    lifts = 0
    crooked_pads = 0
    for anchor,first in product(inv,repeat=2):
        if not commute(anchor,first):
            continue
        p1 = mult[anchor][first]
        for second in central[p1]:
            prefixes += 1
            p2 = mult[p1][second]
            third = mult[p2][minus[anchor]]
            legal = third in central[p2]
            assert legal == (commute(first,second) and commute(anchor,second))
            if not legal:
                continue
            assert third == minus[mult[first][second]] and commute(anchor,third)
            lifts += len(central[anchor])
            rogue = next((pad for pad in central[anchor] if not commute(pad,first)),None)
            if rogue is not None:
                crooked_pads += 1
            if prefixes % 193 == 0 or (rogue is not None and len(examples)<5):
                examples.append((anchor,first,second,third,unit if rogue is None else rogue))
    checked_rows = 0
    for decorated in (False,True):
        source = (1,-2,3)
        anchor_name,end,blocks = print_native([source],decorated)
        masks = ([7,7,7,7,4]+([5,5] if decorated else []))*3+[3]*4
        for anchor,first,second,third,pad in examples:
            table = {1:first,2:minus[second],3:third,anchor_name:anchor}
            cursor = anchor_name
            before = anchor
            for lit in (first,second,third):
                after = mult[before][lit]
                table.update({cursor+1:after,cursor+2:lit,cursor+3:minus[unit]})
                cursor += 3
                if decorated:
                    cursor += 1
                    table[cursor] = minus[before]
                before = after
            table[cursor+1] = pad
            assert cursor+1 == end
            for row,mask in zip(blocks[0],masks):
                ops = [table[abs(v)] if v>0 else minus[table[abs(v)]] for v in row]
                assert all(commute(a,b) for a,b in combinations(ops,2))
                value = unit
                for i,op in enumerate(ops):
                    if (mask >> i) & 1:
                        value = mult[value][op]
                assert value == minus[unit]
                checked_rows += 1
    assert crooked_pads and checked_rows
    return prefixes,lifts,crooked_pads,checked_rows


if __name__ == "__main__":
    formulas,entries,histogram = complete_named_families()
    print("Complete named scalar ranks and row counts",formulas)
    print("Signed noncommuting-spectator products",entries)
    print("Sign conventions and crossed tensor-square pairs",sign_and_square_controls())
    print("Spectator block tests and measured optimum",spectator_comparison(histogram))
    print("Private prefixes, closing pad choices, noncommuting pad controls and literal masks",
          private_mask_elimination())
    print("Old genuine opposite-sign certificates",folded_operator_certificates())
