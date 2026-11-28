"""Exact literal gate and basis-permutation checks for the windowed head circuit."""

from functools import cache
from itertools import product
from random import Random

from alternating_heads_in_native_phases import cycle_clauses
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from windowed_native_orientation_circuit import leaf_controlled_flip, window_native_gates


def printed_phases(k, decorated):
    """Extract each addressed two-spin diagonal with the other path vertices at zero."""
    clauses = cycle_clauses(k)
    anchor, _, blocks = print_native(clauses, decorated)
    stride = len(clauses)//k
    tables = {}
    count = 0
    for i in range(k):
        for role in range(1,8):
            index = i*stride+role-1
            block = blocks[index]
            mediator = anchor+1+index*(10+3*decorated)
            for port, row in ((0,0),(1,6+2*decorated)):
                head = 1+(i+port)%k
                assert abs(clauses[index][port]) == head
                fixed = anchor if port == 0 else mediator+3+decorated
                assert set(map(abs,block[row])) == {mediator, head, fixed}
                masks = literal_masks([block[row]])
                table = tuple(32*loss(masks,(a << (mediator-1)) | (b << (head-1)))
                              for a,b in product(range(2),repeat=2))
                assert tables.setdefault((role,port),table) == table
                count += 4
    return tables,count


def certified_cnots(raw, tables):
    """Use H CZ H = CNOT after checking each actual diagonal, including its sign pulse."""
    raw = tuple(raw)
    result = []
    i = 0
    while i < len(raw):
        gate = raw[i]
        if gate[0] != "H" or i+1 == len(raw) or raw[i+1][0] != "row":
            assert gate[0] in ("H","X","phase")
            result.append(gate)
            i += 1
            continue
        target = gate[1]
        _,leaf,port = raw[i+1]
        assert target in (0,leaf)
        i += 2
        correction = 0
        if raw[i][0] == "phase":
            _,role,correction = raw[i]
            assert role == leaf
            i += 1
        assert raw[i] == ("H",target)
        for a,b in product(range(2),repeat=2):
            phase = tables[leaf,port][2*a+b]+correction*a
            assert phase % 64 == 32*a*b
        result.append(("CNOT",leaf,port,target))
        i += 1
    return tuple(result)


@cache
def diagonal_phase_table(gates):
    """Propagate both target eigenbranches in each local word through exact parity phases."""
    tables = []
    for leaves in range(128):
        word = leaves << 1
        phase = 0
        for gate in gates:
            if gate[0] == "phase":
                _,role,angle = gate
                phase += angle*((word >> role) & 1)
            else:
                kind,leaf,port,target = gate
                assert kind == "CNOT" and port == 0
                control = leaf if target == 0 else 0
                word ^= ((word >> control) & 1) << target
        assert word == leaves << 1
        tables.append(phase % 64)
    return tuple(tables)


def classical_gates(raw, tables):
    """Require each remaining Hadamard pair to implement a permutation with zero phase."""
    gates = certified_cnots(raw,tables)
    result = []
    i = 0
    while i < len(gates):
        gate = gates[i]
        if gate[0] != "H":
            assert gate[0] in ("CNOT","X")
            result.append(gate)
            i += 1
            continue
        _,target = gate
        j = i+1
        while gates[j][0] != "H":
            j += 1
        assert gates[j] == gate and target != 0
        phases = diagonal_phase_table(gates[i+1:j])
        mask = 1 << (target-1)
        flips = []
        for leaves in range(128):
            assert phases[leaves & ~mask] == 0
            opposite = phases[leaves | mask]
            assert opposite in (0,32)
            flips.append(opposite//32)
        result.append(("conditional",target,tuple(flips)))
        i = j+1
    return tuple(result)


def evolve(words, gates):
    words = list(words)
    for kind,role,*args in gates:
        if kind == "CNOT":
            port,target = args
            for i in range(len(words)):
                adjacent = (i+port)%len(words)
                if target == 0:
                    words[adjacent] ^= (words[i] >> role) & 1
                else:
                    words[i] ^= (words[adjacent] & 1) << role
        elif kind == "X":
            words = [word ^ (1 << role) for word in words]
        else:
            assert kind == "conditional" and all(word % 2 == 0 for word in words)
            table, = args
            words = [word ^ (table[word >> 1] << role) for word in words]
    return tuple(words)


def displacement_oracle(marks, values, differences, length):
    """Read original marks in arrival order and propagate each value across its arc."""
    k = len(marks)
    output = []
    for i in range(k):
        visits = parity = head = 0
        for distance in range(length):
            origin = (i-distance)%k
            if marks[origin]:
                if visits % 8 == 0:
                    head ^= values[origin] ^ parity
                visits += 1
            parity ^= differences[(origin-1)%k]
        origin = (i-length)%k
        output.append(head | (marks[origin] << 1) | ((values[origin]^parity) << 2)
                      | (differences[i] << 3) | ((visits % 8) << 5))
    return tuple(output)


def controls():
    rows = entries = cycles = 0
    rng = Random(1674)
    for decorated in (False,True):
        for k,length in ((4,4),(6,5),(10,10)):
            tables,count = printed_phases(k,decorated)
            rows += count
            if k == 4:
                for controls,target in (((3,),2), ((1,5),6), ((1,5,6),7),
                                        ((5,6,7,1,2),4)):
                    local = classical_gates(leaf_controlled_flip(controls,target),tables)
                    for leaves in range(128):
                        word = leaves << 1
                        enabled = all((word >> i) & 1 for i in controls)
                        assert evolve((word,),local) == (word ^ (enabled << target),)
                        entries += 1
            stream = tuple(window_native_gates(k,length))
            assert sum(g[0] == "row" for g in stream) == 464*length+3
            gates = classical_gates(stream,tables)
            for trial in range(16):
                marks = [1 if trial == 0 else 0 if trial == 1 else rng.randrange(2) for _ in range(k)]
                values = [rng.randrange(2) for _ in range(k)]
                changes = [rng.randrange(2) for _ in range(k)]
                initial = [(m << 1) | (v << 2) | (c << 3) for m,v,c in zip(marks,values,changes)]
                assert evolve(initial,gates) == displacement_oracle(marks,values,changes,length)
                cycles += 1
    return rows,entries,cycles


if __name__ == "__main__":
    print("Literal row entries, complete local flip words and full compiled cycles", controls())
