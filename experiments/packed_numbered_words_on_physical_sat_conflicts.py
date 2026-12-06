"""Validate a file of signed little-endian int32 native triples and backtrace indexed SAT words."""

from dataclasses import dataclass
from pathlib import Path

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_source
from reading_binary_low_services_from_supported_triangles import TriangleServicePair, triangle_service_layouts


def chunks(rows, size=65536):
    for start in range(0, len(rows), size):
        yield rows[start:start+size]


def template_keys(sorted_symbols):
    return ((sorted_symbols[:, 0]+16)*32 + sorted_symbols[:, 1]+16)*32 + sorted_symbols[:, 2]+16


def templates(decorated):
    # All three source symbols occupy the same positive placeholder in a row's type.
    _, _, (native,) = print_native([(1, 2, 3)], decorated)
    lookup = np.full(32**3, -1, dtype=np.int8)
    slots = np.full(len(native), -1, dtype=np.int8)
    for i, row in enumerate(native):
        codes = []
        for lit in row:
            if abs(lit) < 4:
                slots[i] = abs(lit)-1
                codes.append(1)
            else:
                codes.append((1 if lit > 0 else -1)*(abs(lit)-2))
        key, = template_keys(np.array([sorted(codes)], dtype=np.int64))
        assert lookup[key] == -1
        lookup[key] = i
    return lookup, slots


def recover_layout(rows, largest, decorated):
    row_count, stride = (25, 13) if decorated else (19, 10)
    count, remainder = divmod(len(rows), row_count)
    anchor = largest - count*stride
    if remainder or not count or count%60 or anchor <= 1:
        raise ValueError("inconsistent numbered length")
    lookup, slots = templates(decorated)
    seen = np.zeros(count, dtype=np.uint32)
    lower = np.full(3*count, 2**31-1, dtype=np.int32)
    upper = np.full(3*count, -(2**31), dtype=np.int32)
    for panel in chunks(rows):
        signed = panel.astype(np.int64)
        names = np.abs(signed)
        owner = (names.max(axis=1)-anchor-1)//stride
        if np.any(owner < 0) or np.any(owner >= count) or np.any(names == 0):
            raise ValueError("no numbered owner for a clause")
        private = names > anchor
        offset = names - (anchor + stride*owner[:, None])
        if np.any(private & ((offset <= 0) | (offset > stride))):
            raise ValueError("a clause crosses private blocks")
        source = names < anchor
        code = np.where(private, offset+2, 2) * np.sign(signed)
        code[source] = 1
        kinds = lookup[template_keys(np.sort(code, axis=1))]
        if np.any(kinds < 0):
            raise ValueError("unknown numbered clause shape")
        np.bitwise_or.at(seen, owner, np.left_shift(np.uint32(1), kinds.astype(np.uint32)))
        slot = slots[kinds]
        keep = slot >= 0
        address = 3*owner[keep]+slot[keep]
        value = np.where(source, signed, 0).sum(axis=1)[keep].astype(np.int32)
        np.minimum.at(lower, address, value)
        np.maximum.at(upper, address, value)
    if np.any(seen != (1 << row_count)-1) or not np.array_equal(lower, upper):
        raise ValueError("a numbered row is missing or its signed source literal disagrees")
    ordinary = lower.reshape(count, 3)
    if int(np.abs(ordinary.astype(np.int64)).max())+1 != anchor:
        raise ValueError("the common anchor does not follow the numbered source")
    return record_source(ordinary.tolist()), ordinary, anchor


@dataclass
class PackedWord:
    anchor: int
    source_names: np.ndarray
    source_bits: np.ndarray
    private_bits: np.ndarray

    def __getitem__(self, name):
        if name == self.anchor:
            return 0
        if name > self.anchor:
            j = name-self.anchor-1
            if j < self.private_bits.size:
                return int(self.private_bits.flat[j])
        else:
            j = int(np.searchsorted(self.source_names, name))
            if j < len(self.source_names) and self.source_names[j] == name:
                return int(self.source_bits[j])
        raise KeyError(name)

    def score(self, rows):
        total = 0
        tail = self.private_bits.ravel()
        for panel in chunks(rows):
            names = np.abs(panel.astype(np.int64))
            bits = np.zeros(panel.shape, dtype=np.uint8)
            old, private = names < self.anchor, names > self.anchor
            bits[old] = self.source_bits[np.searchsorted(self.source_names, names[old])]
            bits[private] = tail[names[private]-self.anchor-1]
            total += int(np.count_nonzero(np.all(bits == (panel < 0), axis=1)))
        return total


class PackedNative:
    def __init__(self, filename):
        size = Path(filename).stat().st_size
        if not size or size%12:
            raise ValueError("expected complete signed little-endian int32 triples")
        self.rows = np.memmap(filename, dtype="<i4", mode="r", shape=(size//12, 3))
        largest = max(int(np.abs(panel.astype(np.int64)).max()) for panel in chunks(self.rows))
        for decorated in (False, True):
            try:
                self.raw, self.ordinary, self.anchor = recover_layout(self.rows, largest, decorated)
            except ValueError:
                continue
            self.decorated = decorated
            break
        else:
            raise ValueError("neither numbered physical layout matches the received rows")
        self.names, flat = np.unique(np.abs(self.ordinary), return_inverse=True)
        self.address = flat.reshape(self.ordinary.shape)

    def word(self, exterior, flip, *, fixed_pivots=None):
        bits = np.zeros(len(self.names), dtype=np.uint8)
        sites = np.fromiter(exterior, dtype=np.int32, count=len(exterior))
        bits[np.searchsorted(self.names, sites)] = np.fromiter(exterior.values(), dtype=np.uint8) ^ flip
        bad = self.ordinary < 0
        critical = np.all(bits[self.address[:, 1:]] == bad[:, 1:], axis=1).reshape(-1, 30)
        negative = bad[:, 0].reshape(-1, 30)
        pos = (critical & ~negative).sum(axis=1)
        neg = (critical & negative).sum(axis=1)
        pivots = pos > neg
        if fixed_pivots:
            first = abs(int(self.ordinary[0, 0]))
            for pivot,value in fixed_pivots.items():
                index = pivot-first
                if not 0 <= index < len(pivots) or value not in (0,1):
                    raise ValueError("invalid prescribed numbered pivot")
                pivots[index] = value
        bits[self.address[::30, 0]] = pivots
        paid = int(np.where(pivots,neg,pos).sum())
        truth = bits[self.address] ^ bad
        step = 3 + int(self.decorated)
        private = np.zeros((len(self.ordinary), 3*step+1), dtype=np.uint8)
        previous = np.zeros(len(self.ordinary), dtype=np.uint8)
        for j in range(3):
            if self.decorated:
                private[:, j*step+3] = previous ^ 1
            previous = previous | truth[:, j]
            private[:, j*step] = previous
            private[:, j*step+1:j*step+3] = 1
        word = PackedWord(self.anchor, self.names, bits, private)
        loss = word.score(self.rows)
        if loss != paid:
            raise ArithmeticError("the full physical word disagrees with its pivot charge")
        return word, loss

    def triangle_words(self, choose, source_type):
        return self.compare_triangle_words((choose,), source_type)[0]

    def compare_triangle_words(self, choices, source_type):
        """Score separate old-word procedures with the same received signed quotient and triangle tests."""
        choices = tuple(choices)
        if not choices:
            return ()
        stars = {s.pivot: self.raw.rows[30*i:30*(i+1)] for i, s in enumerate(self.raw.stars)}
        best = [None]*len(choices)
        for length, layout in triangle_service_layouts(self.raw, stars, None, source_type):
            for j, choose in enumerate(choices):
                previous = best[j]
                if previous is not None and max(previous.costs) == 0:
                    continue
                old, price, exterior = layout.fit(choose, copy_counts=len(choices)>1)
                words, costs = zip(*(self.word(exterior, flip) for flip in (0, 1)), strict=True)
                if sum(costs) > price:
                    raise ArithmeticError("literal losses exceeded the fixed-selector price")
                if previous is None or (max(costs), sum(costs)) < (max(previous.costs), sum(previous.costs)):
                    best[j] = TriangleServicePair(length, old, price, costs, words, layout.clauses)
            if all(pair is not None and max(pair.costs) == 0 for pair in best):
                break
        return tuple(best)
