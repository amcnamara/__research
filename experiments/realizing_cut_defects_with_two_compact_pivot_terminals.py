"""Represent a signed graph edge parity by a connected collection of compact exterior cycles."""

from collections import Counter
from dataclasses import dataclass

import networkx as nx

from interpolating_a_basis_of_the_original_pivot_parities import insert
from whole_component_pivot_laws import model_from_rows, phase


@dataclass
class EdgeParitySource:
    rows: list
    terminal: dict
    blocks: dict
    target: dict
    half: int

    def fixed_word(self,boundary):
        """Pay exactly one selected ordinary parity defect per failed terminal edge."""
        if any(boundary.get(v) not in (0,1) for v in self.terminal):
            raise ValueError("every graph vertex needs a Boolean terminal value")
        errors = {indices[0] for (u,v),indices in self.blocks.items()
                  if boundary[u] ^ boundary[v] != self.target[u,v]}
        names = sorted({abs(x) for row in self.rows for x in row})
        index = {v:i for i,v in enumerate(names)}
        basis = {}
        for v,p in self.terminal.items():
            insert(basis,1 << index[p],boundary[v])
        for e,row in enumerate(self.rows):
            mask = sum(1 << index[abs(x)] for x in row)
            if not insert(basis,mask,phase(row) ^ (e in errors)):
                raise ArithmeticError("terminal parity correction did not extend")
        x = 0
        for j,(m,b) in sorted(basis.items()):
            x |= (b ^ ((m & x).bit_count()%2)) << j
        word = {v:(x >> i)&1 for v,i in index.items()}
        actual = {e for e,row in enumerate(self.rows) if sum(word[abs(v)] == (v > 0) for v in row)%2 == 0}
        if actual != errors:
            raise ArithmeticError("terminal construction has the wrong literal parity failures")
        return word,actual


def graph_edge_source(graph,cell,targets=None,half=15):
    """Replace a nonbridge of each private regular graph by the two external pivot sockets."""
    if (not graph or not cell or not nx.is_connected(graph) or not nx.is_connected(cell) or
            graph.is_multigraph() or cell.is_multigraph() or nx.number_of_selfloops(graph) or
            nx.number_of_selfloops(cell) or graph.number_of_edges() < 1 or
            max(dict(graph.degree).values()) > half):
        raise ValueError("connected simple source with enough pivot slots and a connected simple cell required")
    degrees = set(dict(cell.degree).values())
    if len(degrees) != 1 or min(degrees) < 3:
        raise ValueError("every cell vertex must support a proper exterior cycle of the same length")
    terminals = tuple(nx.find_cycle(cell)[0])
    removed = frozenset(terminals)
    terminal = {v:i+1 for i,v in enumerate(sorted(graph))}
    next_name = len(terminal)+1
    rows,blocks,desired = [],{},{}
    pivots = set(terminal.values())
    for u,v in sorted(tuple(sorted(edge)) for edge in graph.edges):
        edge = u,v
        target = 1 if targets is None else targets[edge]
        if target not in (0,1):
            raise ValueError("expected a bit for every input edge")
        desired[edge] = target
        labels = {}
        for e in cell.edges:
            key = frozenset(e)
            if key != removed:
                labels[key] = next_name
                pivots.add(next_name)
                next_name += 1
        first = len(rows)
        for node in sorted(cell):
            neighbors = sorted(cell[node])
            sites = range(next_name,next_name+len(neighbors))
            next_name += len(sites)
            for j,other in enumerate(neighbors):
                key = frozenset((node,other))
                if key == removed:
                    p = terminal[u if node == terminals[0] else v]
                else:
                    p = labels[key]
                if len(rows) == first and target:
                    p = -p
                rows.append((p,sites[j],sites[(j+1)%len(sites)]))
        blocks[edge] = tuple(range(first,len(rows)))
    counts = Counter(r[0] for r in rows)
    for p in sorted(pivots):
        for lit in (p,-p):
            if counts[lit] > half:
                raise ValueError("terminal incidence exceeds the signed capacity")
            for _ in range(half-counts[lit]):
                rows.append((lit,next_name,next_name+1))
                next_name += 2
    model = model_from_rows(rows,half)
    if not nx.is_connected(model.interaction):
        raise ArithmeticError("the assembled signed verifier is disconnected")
    return EdgeParitySource(model.rows,terminal,blocks,desired,half)
