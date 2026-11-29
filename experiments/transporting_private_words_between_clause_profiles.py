"""Transport complete numbered five-row printer words by their integer energies."""

from functools import cache

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


def _truth_patterns(rows, junctions):
    return tuple(sum((((junctions >> (abs(lit)-1)) & 1) ^ (lit < 0)) << position
                     for position, lit in enumerate(row)) for row in rows)


@cache
def _cell_table(decorated, anchor, truth):
    """Rank all private words in increasing integer order at each exact energy."""
    anchor_name, last, blocks = print_native(((1, 2, 3),), decorated)
    masks = literal_masks(blocks[0])
    prefix = truth | (anchor << (anchor_name-1))
    buckets = [[] for _ in range(len(masks)+1)]
    index = []
    for private in range(1 << (last-anchor_name)):
        energy = loss(masks, prefix | (private << anchor_name))
        index.append((energy, len(buckets[energy])))
        buckets[energy].append(private)
    return index, buckets


def _energy_splits(left, right, total):
    """All attainable ordered energy splits and their multiplicities."""
    for energy in range(max(0, total-len(right)+1), min(total+1, len(left))):
        other = total-energy
        size = len(left[energy])*len(right[other])
        if size:
            yield energy, other, size


def _rank_group(tables, words):
    first, first_rank = tables[0][0][words[0]]
    left = tables[0][1]
    if len(tables) == 1:
        return first, first_rank
    second, second_rank = tables[1][0][words[1]]
    right = tables[1][1]
    total = first+second
    offset = sum(size for energy, _, size in _energy_splits(left, right, total)
                 if energy < first)
    return total, offset + first_rank*len(right[second]) + second_rank


def _unrank_group(tables, total, index):
    left = tables[0][1]
    if len(tables) == 1:
        return (left[total][index],)
    right = tables[1][1]
    for energy, other, size in _energy_splits(left, right, total):
        if index < size:
            a, b = divmod(index, len(right[other]))
            return left[energy][a], right[other][b]
        index -= size
    raise AssertionError("The receiving clauses have fewer words at this energy")


def _bins(patterns):
    bins = [[] for _ in range(4)]
    for i, truth in enumerate(patterns):
        bins[truth.bit_count()].append(i)
    return bins


def _clause_groups(old, new, decorated):
    """Canonical pairings in original-to-compact order, also used when lifting."""
    left, right = _bins(old), _bins(new)
    for a, b in zip(left, right):
        common = min(len(a), len(b))
        for i in range(common):
            yield (a[i],), (b[i],)
        del a[:common], b[:common]
    if not any(left) and not any(right):
        return
    if not decorated:
        raise ValueError("The bare printer requires matching truth-count profiles")
    # Each remaining pair of two-true clauses trades for one one-true
    # and one three-true clause. Ordering their indices fixes both rankings.
    left_has_twos = bool(left[2])
    twos, others = (left, right) if left_has_twos else (right, left)
    pairs = len(others[1])
    if (any(twos[k] for k in (0, 1, 3)) or others[0] or others[2]
            or len(twos[2]) != 2*pairs or len(others[3]) != pairs):
        raise ValueError("The unmatched clauses do not form decorated energy trades")
    for i in range(pairs):
        two = tuple(twos[2][2*i:2*i+2])
        mixed = (others[1][i], others[3][i])
        yield (two, mixed) if left_has_twos else (mixed, two)


class PrivateWordTransport:
    """Bijection between an original full word and (compact full word, free index).

    Supply a MergedProfilePrint. Each nonnegative integer packs the declared
    junction names first, then the common anchor, then the private names of
    each actual clause in printer order (including its closing pad).
    """

    def __init__(self, reprint, decorated):
        if not reprint.original:
            raise ValueError("The native printer requires at least one source clause")
        if not decorated and not reprint.preserve_profile:
            raise ValueError("A punctured reprint requires the decorated printer")
        self.reprint = reprint
        self.decorated = bool(decorated)
        self.block_width = 13 if decorated else 10
        private_width = self.block_width*len(reprint.original)
        self.original_width = reprint.names + 1 + private_width
        self.compact_width = reprint.width + 1 + private_width

    def _move_blocks(self, private, anchor, old_bits, new_bits, reverse):
        old = _truth_patterns(self.reprint.original, old_bits)
        new = _truth_patterns(self.reprint.rows, new_bits)
        incoming, outgoing = (new, old) if reverse else (old, new)
        mask = (1 << self.block_width)-1
        result = 0
        for left, right in _clause_groups(old, new, self.decorated):
            source, target = (right, left) if reverse else (left, right)
            source_tables = [_cell_table(self.decorated, anchor, incoming[i]) for i in source]
            target_tables = [_cell_table(self.decorated, anchor, outgoing[i]) for i in target]
            words = [(private >> (i*self.block_width)) & mask for i in source]
            energy, index = _rank_group(source_tables, words)
            for i, word in zip(target, _unrank_group(target_tables, energy, index)):
                result |= word << (i*self.block_width)
        return result

    def compress(self, original):
        if type(original) is not int or not 0 <= original < 1 << self.original_width:
            raise ValueError("Word outside the complete original print")
        old = original & ((1 << self.reprint.names)-1)
        new, free = self.reprint.compress(old)
        prefix = original >> self.reprint.names
        anchor = prefix & 1
        moved = self._move_blocks(prefix >> 1, anchor, old, new, False)
        return new | ((anchor | (moved << 1)) << self.reprint.width), free

    def lift(self, compact, free=0):
        if type(compact) is not int or not 0 <= compact < 1 << self.compact_width:
            raise ValueError("Word outside the complete compact print")
        new = compact & ((1 << self.reprint.width)-1)
        old = self.reprint.lift(new, free)
        prefix = compact >> self.reprint.width
        anchor = prefix & 1
        moved = self._move_blocks(prefix >> 1, anchor, old, new, True)
        return old | ((anchor | (moved << 1)) << self.reprint.names)
