"""Bounded-memory batches of the original numbered HALF-CLIQUE rows, in printer order."""

from math import comb

import numpy as np

from check_one_degree_file_on_original_matching_supergraphs import co_graph
from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork, cubic_rows
from disjoint_switches_for_almost_regular_half_clique import addressed_permission


def signed_packets(names, masks):
    """names is (N,3); masks is (N,Q) or (1,Q), in the original packet order."""
    negative = (masks[:, :, None] >> np.arange(3)) & 1
    return np.where(negative, -names[:, None, :], names[:, None, :]).astype(np.int32).reshape(-1, 3)


def batches(count, size=8192):
    for begin in range(0, count, size):
        yield begin, min(count, begin+size)


class StreamedHost:
    def __init__(self, side):
        self.side = side
        self.vertices = 2*side+2
        self.network = CliqueNetwork(self.vertices, side+1)
        ports, slots, _ = cubic_rows(self.network.rows)
        self.slots = np.asarray(slots, dtype=np.int32)
        ports = np.asarray(ports, dtype=np.int32)
        self.ports = ports
        self.m = len(ports)
        largest = int(np.abs(ports).max())
        ring = np.empty((self.m, 6), dtype=np.int32)
        ring[:, 0::2] = (np.arange(3*self.m, dtype=np.int32)+largest+1).reshape(-1, 3)
        ring[:, 1::2] = ports
        windows = (np.arange(6)[:, None]+np.arange(3)[None, :]) % 6
        self.signed = ring[:, windows].reshape(-1, 3)
        labels = np.abs(self.signed).ravel()
        order = np.argsort(labels, kind="stable")
        counts = np.bincount(labels)
        used = np.flatnonzero(counts)
        self.starts = counts.cumsum()-counts
        self.names = used[np.argsort(order[self.starts[used]])]
        self.counts = counts
        self.sites = (order+1).astype(np.int32)
        assert len(self.names) == 4*self.m and set(counts[used]) == {3, 9}

    def materialize(self, selected):
        """Original complete lift, with vectorized copies and exact-one panel extensions."""
        raw = self.network.evaluate({i+1 for i, value in enumerate(selected) if value})
        values = np.frombuffer(raw, dtype=np.uint8)[self.slots]
        ports = values[np.abs(self.ports)] ^ (self.ports < 0)
        assert np.all(ports.sum(axis=1) == 1)
        named = np.concatenate((values, ports[:, (1, 2, 0)].ravel()))
        word = np.zeros(60*self.m+3*comb(self.vertices, 2)+1, dtype=np.uint8)
        word[1:18*self.m+1] = named[np.abs(self.signed)].ravel()
        word[18*self.m+1:30*self.m+1] = np.repeat(named[self.names], 3)
        return word

    def body(self):
        m = self.m
        patterns = np.asarray([[v for v in range(8) if (v ^ s).bit_count() != 1] for s in range(8)])
        for a, b in batches(6*m):
            signs = self.signed[a:b] < 0
            flip = signs[:, 0].astype(int)+2*signs[:, 1]+4*signs[:, 2]
            names = np.arange(3*a+1, 3*b+1, dtype=np.int32).reshape(-1, 3)
            yield signed_packets(names, patterns[flip])
        # Ternary equalities in order of first use, then all fixed-zero guard triples.
        for offset, triples, masks in ((18*m, 4*m, range(1, 7)), (30*m, 10*m, range(1, 8))):
            for a, b in batches(triples):
                names = np.arange(offset+3*a+1, offset+3*b+1, dtype=np.int32).reshape(-1, 3)
                yield signed_packets(names, np.array([list(masks)]))

        guard = 30*m+1
        for a, b in batches(len(self.names)):
            groups = self.names[a:b]
            weights = self.counts[groups]+3
            offsets = weights.cumsum()-weights
            block = np.empty((int(weights.sum()), 3), dtype=np.int32)
            block[:, 2] = np.arange(guard, guard+len(block))
            guard += len(block)
            for count in (3, 9):
                idx = np.flatnonzero(weights == count+3)
                if len(idx) == 0:
                    continue
                labels = groups[idx]
                site_ids = self.sites[self.starts[labels, None]+np.arange(count)]
                cycles = np.empty((len(idx), 3, 1+count//3), dtype=np.int32)
                cycles[:, :, 0] = (18*m+3*(a+idx)+1)[:, None]+np.arange(3)
                cycles[:, :, 1:] = site_ids.reshape(len(idx), count//3, 3).transpose(0, 2, 1)
                where = offsets[idx, None]+np.arange(count+3)
                block[where, 0] = -cycles.reshape(len(idx), -1)
                block[where, 1] = np.roll(cycles, -1, axis=2).reshape(len(idx), -1)
            yield block
        assert guard == 60*m+1

    def suffix(self, missing):
        edges = co_graph(self.side, missing)
        assert len(edges) == comb(self.vertices, 2)
        rows = []
        for rank, enabled in enumerate(edges):
            _, packet, _ = addressed_permission(self.vertices, rank, enabled, False)
            rows.extend(packet)
        return np.asarray(rows, dtype=np.int32)
