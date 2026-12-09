"""Small truth-table replacement of the relevance subroutine on a genuine reset walk."""

from fractions import Fraction
from functools import cache


def bank(word, address):
    return (word >> (3*address)) & 7


def set_bank(word, address, data):
    shift = 3*address
    return (word & ~(7 << shift)) | (data << shift)


def preferred(row):
    return (row & 1) ^ ((row >> 1) & 1)


@cache
def distribution(word):
    # Reversible two-bit parity followed by a five-fair-bit coin. The losing root
    # branch is directed to node 2; that node applies H to a fresh zero and reads it.
    root = bank(word, 0)
    escape = 1 + (root >> 2)
    result = []
    for head in range(3):
        first = escape if head == 2 else (32-escape if head == preferred(root) else 0)
        row = bank(word, head+1)
        leak = 1 + (row >> 2)
        for terminal in range(2):
            if head == 2:
                second = 16
            else:
                second = 32-leak if terminal == preferred(row) else leak
            result.append(first*second)
    assert sum(result) == 1024
    return tuple(result)


def decision(table, selected):
    mass = sum(p for i, p in enumerate(distribution(table)) if selected & (1 << i))
    assert 3*mass <= 1024 or 3*mass >= 2048
    return int(3*mass >= 2048)


@cache
def succinct_probe(sparse, address, selected):
    truth = [decision(set_bank(sparse, address, data), selected) for data in range(8)]
    relevant = tuple(i for i in range(3) if any(
        answer != truth[data ^ (1 << i)] for data, answer in enumerate(truth)))
    return truth, relevant


def acquired_decision(real):
    sparse = 0
    reads = []
    def read_choice(address, masks):
        nonlocal sparse
        data = 0
        label = 0
        observed = {}
        for j, selected in enumerate(masks):
            truth, sites = succinct_probe(sparse, address, selected)
            for i in sites:
                if i not in observed:
                    observed[i] = (bank(real, address) >> i) & 1
                    reads.append((address, i))
                data |= observed[i] << i
            label |= truth[data] << j
        sparse = set_bank(sparse, address, data)
        return label

    # Prefix label encoded in two bits. Leaf indices in order (0,0)..(2,1).
    head = read_choice(0, [0b001100, 0b110000])
    tail = read_choice(head+1, [1 << (2*head+1)])
    return 2*head+tail, sparse, tuple(reads)


def audit():
    changed = poison_tests = completions = 0
    for real in range(4096):
        leaf, sparse, reads = acquired_decision(real)
        assert len(reads) == len(set(reads)) == 4
        assert 3*distribution(real)[leaf] >= 2048
        assert 3*distribution(sparse)[leaf] >= 2048
        changed += distribution(real) != distribution(sparse)
        for selected in range(64):
            assert decision(real, selected) == ((selected >> leaf) & 1)
            completions += 1
        # At the freshly reset unreachable-as-majority prefix 2 the LOCAL sign
        # bit has probability 1/2. Its GLOBAL synthetic predicate is always zero.
        truth, sites = succinct_probe(sparse, 3, 0b100000)
        assert truth == [0]*8 and not sites
        poison_tests += 1
    return completions, changed, poison_tests


def lost_phase_and_shared_bank():
    # Integer Hadamard amplitudes before normalization. The first visible
    # prefix is constant, though its private state keeps the old phase.
    phases = []
    for value in (0, 1):
        left, right = 1, (-1)**value
        weights = ((left+right)**2, (left-right)**2)
        assert weights[value] == 4 and weights[1-value] == 0
        phases.append(weights)
    # Stage one records the table bit, stage two checks it again. Only
    # inconsistent copies trigger two fair fresh bits (and four terminal labels).
    completions = [((a,b), Fraction(1, 2) if a != b else Fraction(a))
                   for a in (0,1) for b in (0,1)]
    assert all(val in (0,1) for (a,b),val in completions if a == b)
    assert all(val == Fraction(1,2) for (a,b),val in completions if a != b)
    return phases, completions


if __name__ == "__main__":
    print("terminal decisions, unequal representative laws, globally gapped poisoned prefixes", audit())
    print("stored relative phase and conflicting duplicated routing addresses", lost_phase_and_shared_bank())
