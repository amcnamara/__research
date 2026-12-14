"""Invert the anonymous quadratic norm graph projection on its promised inputs.

Input is a pair of systematic arrays in physical order, or dense matrices.
The first stage exposes only a graph to the supplier of a three-coloring.
"""
from dataclasses import dataclass

import numpy as np

from lifting_signed_demand_words_by_coordinatewise_squares import compact_lift, row_profile
from reading_a_coloring_from_scaled_demand_quotients import chart_from_rays
from reading_graph_edges_on_scrambled_quadratic_norm_checks import (
    correspondence, observe, systematic,
)


def separate(q, rows):
    """Separate pair directions in any systematic basis, retaining sparse rows."""
    pairs, dense = [], []
    first = {}
    for p, sites, data in rows:
        if len(sites) <= 2:
            if len(sites) != 2:
                raise ValueError("private singleton")
            pairs.append(tuple((int(j), int(x)) for j, x in zip(sites, data)))
            continue
        other = sites != p
        x = int(data[other][0])
        norm = data[other]*pow(x, -1, q) % q
        key = sites[other].astype(np.int64, copy=False).tobytes(), norm.astype(np.uint8).tobytes()
        if key in first:
            r, y = first[key]
            pairs.append(((p, 1), (r, -x*pow(y, -1, q) % q)))
        else:
            first[key] = p, x
            dense.append((sites, data))
    return pairs, dense


def attach(q, labels, count, rows):
    """Label tail directions by intersection. Never assign a reserve pair."""
    pairs, dense = separate(q, rows)
    reserved = np.zeros(len(labels), dtype=bool)
    reserved[[j for pair in pairs for j, _ in pair]] = True
    owner = labels.copy()
    owner[reserved] = -1
    tables = [[] for _ in range(count)]
    minimum = len(owner)
    for sites, data in dense:
        tail = sites[~reserved[sites]]
        seen = labels[tail]
        live = seen[seen >= 0]
        if not len(live) or np.any(live != live[0]):
            raise ValueError("table direction misses its unique ray")
        minimum = min(minimum, len(live))
        e = int(live[0])
        occupied = owner[tail]
        if np.any((occupied >= 0) & (occupied != e)):
            raise ValueError("incompatible table directions")
        owner[tail] = e
        tables[e].append((sites, data))
    if np.any((owner < 0) != reserved) or not all(tables):
        raise ValueError("missing private tail")
    tails = tuple(np.flatnonzero(owner == e) for e in range(count))
    return pairs, tables, tails, minimum


def fill(q, out, pairs):
    moves = 0
    for pair in pairs:
        if all(out[j] for j, _ in pair):
            continue
        a = next(a for a in (1, -1) if all((int(out[j])+a*v) % q for j, v in pair))
        for j, v in pair:
            out[j] = (int(out[j])+a*v) % q
        moves += 1
    return moves


def verify(q, columns, word):
    prediction = np.zeros(len(word), dtype=np.uint8)
    for p, sites, data in columns:
        prediction[sites] = (prediction[sites]+int(word[p])*data) % q
    if not np.array_equal(prediction, word):
        raise ValueError("physical word fails received equations")


@dataclass
class Side:
    observed: object
    leaders: tuple
    columns: tuple
    pairs: list
    tables: list
    tails: tuple
    minimum: int

    def chart(self, order):
        names = [self.observed.names[i] for i in order]
        rays = {r: j for j, r in enumerate(names)}
        return chart_from_rays(self.observed.q, len(self.leaders)+1,
                               rays, dict.fromkeys(rays, 0), 0)

    def materialize(self, order, colors):
        q = self.observed.q
        chart, scales = self.chart(order)
        values = np.zeros(len(order), dtype=np.int64)
        for j, (x, y) in chart.edges.items():
            values[order[j]] = (colors[y]-colors[x])*pow(scales[j], -1, q) % q
        M = np.asarray(self.observed.names, dtype=np.int64).T
        U, pivots = row_profile(q, M)
        if len(pivots) != len(self.leaders):
            raise ValueError("leader coordinates have lost rank")
        weights = values[pivots] @ U % q
        if not np.array_equal(weights @ M % q, values):
            raise ValueError("requested edge values incompatible")
        out = np.zeros(len(self.observed.labels), dtype=np.uint8)
        for w, row in zip(weights, self.leaders, strict=True):
            out = (out+int(w)*row) % q
        index = np.full(len(out), -1, dtype=np.int64)
        for e, tail in enumerate(self.tails):
            if not values[e]:
                continue
            index[tail] = np.arange(len(tail))
            X = np.zeros((len(self.tables[e]), len(tail)), dtype=np.int64)
            for i, (sites, data) in enumerate(self.tables[e]):
                cols = index[sites]
                use = cols >= 0
                X[i, cols[use]] = data[use]
            answer = compact_lift(q, out[tail], list(X))
            if answer.ambiguities:
                raise ValueError("missing mixed rank certificate")
            # Include every reserve entry of each added row.
            for a, (sites, data) in zip(answer.coefficients, self.tables[e], strict=True):
                out[sites] = (out[sites]+int(a)*data) % q
            if not np.array_equal(out[tail], answer.word):
                raise ValueError("private additions changed a different tail")
            index[tail] = -1
        moves = fill(q, out, self.pairs)
        verify(q, self.columns, out)
        return out, moves


def read_side(q, columns, n, *, c=1, scaled=False):
    columns = tuple(columns)
    obs, leaders, rows = observe(q, columns, np.zeros(n, dtype=np.uint8),
                                 c=c, scaled=scaled, decompose=True)
    return Side(obs, leaders, columns, *attach(q, obs.labels, len(obs.names), rows))


class Anonymous:
    def __init__(self, left, right):
        self.sides = left, right
        aligned, _ = correspondence(left.observed, right.observed)
        self.orders = tuple(range(len(aligned))), aligned
        chart = left.chart(self.orders[0])[0]
        if right.chart(aligned)[0].edges != chart.edges:
            raise ValueError("inconsistent common graph")
        self.chart = chart
        V = tuple(i for i in range(len(chart.values)) if i not in chart.universal[:12])
        self.graph = V, tuple((i, j) for i, j in chart.edges.values() if i in V and j in V)

    def potentials(self, supplied):
        V, E = self.graph
        if (set(supplied) != set(V) or not set(supplied.values()) <= {0, 1, 2}
                or any(supplied[i] == supplied[j] for i, j in E)):
            raise ValueError("bad three-coloring")
        colors = dict(zip(self.chart.universal[:12], range(12)))
        colors.update({i: 12+int(c) for i, c in supplied.items()})
        return colors

    def lift(self, supplied):
        colors = self.potentials(supplied)
        outputs = [s.materialize(o, colors) for s, o in zip(self.sides, self.orders)]
        if np.any((outputs[0][0] == 0) & (outputs[1][0] == 0)):
            raise ValueError("physical coincidence")
        return outputs


def recover(H3, H5, c=1):
    """Entry on dense check matrices in a common physical order."""
    n = len(H3[0])
    if len(H5[0]) != n:
        raise ValueError("different lengths")
    return Anonymous(*(read_side(q, systematic(q, H), n, c=c)
                       for q, H in ((3, H3), (5, H5))))
