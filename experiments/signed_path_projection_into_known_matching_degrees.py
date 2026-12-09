"""Split the left vertices into paths with one signed pair of ports per input cell."""

from dataclasses import dataclass
from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter


def signed_image(n, cells, matrix):
    if type(matrix) is not int or not 0 <= matrix < 1 << (n*n):
        raise ValueError("source matrix outside its declared side")
    ones = n*n+1
    target = 0
    for index, cell in enumerate(cells):
        if cell == ones:
            present = True
        elif cell == 0:
            present = False
        else:
            present = bool(matrix & (1 << (abs(cell)-1))) == (cell > 0)
        target |= int(present) << index
    return target


def positive_permission_circuit(layout):
    """Output all target positive permissions when only positive source bits are supplied."""
    count = layout.n*layout.n
    circuit, opposite = layer_inverter(count, list(range(count+1)))
    zero = circuit.gate(0, ())
    one = circuit.gate(1, ())
    rails = {0: one, count+1: zero}
    for i, wire in enumerate(opposite, 1):
        rails[i] = i-1
        rails[-i] = wire
    return circuit, tuple(rails[cell] for cell in layout.cells)


@dataclass
class PathProjection:
    n: int
    cells: tuple
    degrees: tuple

    @property
    def size(self):
        return len(self.degrees)

    def image(self, matrix):
        return signed_image(self.n, self.cells, matrix)

    def pull_matching(self, selected):
        size = self.size
        assert len(selected) == size and set(selected) == set(range(size))
        assert selected[-1] == size-1
        source = []
        for i in range(self.n):
            group = selected[self.n*i:self.n*(i+1)]
            external, = (j for j in group if j < self.n)
            assert group[external] == external
            source.append(external)
        assert set(source) == set(range(self.n))
        return tuple(source)

    def pull_clique(self, left, right):
        assert len(left)+len(right) >= self.size+1
        source_left = {i for i in range(self.n)
                       if all(i*self.n+j in left for j in range(self.n))}
        source_right = {j for j in right if j < self.n}
        assert len(source_left)+len(source_right) >= self.n+1
        return source_left, source_right

    def lift_matching(self, matching):
        n = self.n
        if set(matching) != set(range(n)) or len(matching) != n:
            raise ValueError("expected a source permutation")
        result = []
        for i, target in enumerate(matching):
            for j in range(n):
                if j == target:
                    result.append(target)
                else:
                    result.append(n+i*(n-1)+j-(j > target))
        return tuple([*result, self.size-1])


def path_projection(n):
    if type(n) is not int or n < 2:
        raise ValueError("expected a source side of at least two")
    size = n*n+1
    cells = [0]*(size*size)
    degrees = []
    for i in range(n):
        for j in range(n):
            row = i*n+j
            cells[row*size+j] = row+1
            cells[row*size+size-1] = -(row+1)
            if j:
                cells[row*size+n+i*(n-1)+j-1] = size
            if j+1 < n:
                cells[row*size+n+i*(n-1)+j] = size
            degrees.append(1+(j > 0)+(j+1 < n))
    cells[-1] = size
    return PathProjection(n, tuple(cells), tuple([*degrees, 1]))
