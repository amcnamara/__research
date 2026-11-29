"""Decode robust lexicographic witnesses and implement the reduction from dense search."""

from early_failed_rows_on_a_succinct_dense_ring import failed_label


def copies_for_row_exponent(input_bits, epsilon_numerator, epsilon_denominator):
    if not 0 < epsilon_numerator <= epsilon_denominator or input_bits < 0:
        raise ValueError("Expected a nonnegative input size and epsilon in (0,1]")
    power = (epsilon_denominator - 1) // epsilon_numerator
    return 1 << (power*(input_bits+10))


def decode_group(ring, label, mode, anchor=0):
    width = {"raw": 1, "bare": 19, "decorated": 25}[mode]
    cell = label // (8*width)
    if not 0 <= cell < ring.cells or label != failed_label(cell, mode, anchor) or not ring.active(cell):
        raise ValueError("Given label is not a failed row on the supplied word")
    group = cell // ring.copies
    return group if group < ring.seeds else None


def choose_with_dense_finder(bits, budget, accept, find_dense):
    """Return an early address or the first padding address using a half-dense circuit finder."""
    size = 1 << bits
    if not 1 <= budget <= size:
        raise ValueError("Rank budget outside the early input table")
    cell_bits = max(0, (budget//2).bit_length()-1)
    block = 1 << cell_bits
    if block == 1:
        return next((j for j in range(size) if accept(j)), size)
    trials = (4*size+budget-1)//budget
    mask = block-1
    for start in range(0, size, block):
        def witness(tape):
            for j in range(trials):
                index = start+((tape >> (cell_bits*j)) & mask)
                if accept(index):
                    return index
            return None
        tape = find_dense(trials*cell_bits, lambda word: witness(word) is not None)
        if isinstance(tape, int) and 0 <= tape < 1 << (trials*cell_bits):
            index = witness(tape)
            if index is not None:
                return index
    return size
