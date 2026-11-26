"""Exhaust the diagonal-minimality criterion and compare coloured span to all targets."""
from itertools import combinations, product


def matvec(columns, word):
    out = 0
    for i, column in enumerate(columns):
        if word >> i & 1:
            out ^= column
    return out


def main():
    n = 4
    edges = list(combinations(range(n), 2))
    masks = range(1 << n)
    checked = 0
    targets = 0
    for graph in range(1 << len(edges)):
        columns = [0] * n
        for i, (v, w) in enumerate(edges):
            if graph >> i & 1:
                columns[v] ^= 1 << w
                columns[w] ^= 1 << v
        neighbours = [matvec(columns, x) for x in masks]
        even = [x for x in masks if not x & neighbours[x]]
        for labels in ((1, 2, 4, 7), (1, 1, 0, 2), (1, 2, 2, 3), (7, 7, 7, 7)):
            signature = [matvec(labels, x) for x in masks]
            feasible_targets = {signature[x] for x in even}
            coloured = set()
            for choices in product(range(3), repeat=n):
                total = 0
                for i, choice in enumerate(choices):
                    if choice == 1:
                        total ^= columns[i] ^ (labels[i] << n)
                    elif choice == 2:
                        total ^= 1 << i
                if not total & ((1 << n)-1):
                    coloured.add(total >> n)
            assert coloured == feasible_targets
            targets += 8
            for s in even:
                minimal = not any(x != s and x & s == x and signature[x] == signature[s] for x in even)
                subwords = [z for z in masks if z and z & s == z and not signature[z]]
                diagonals = [d for d in masks if d & s == d]
                injective = all((neighbours[z] & s) != (d & z) for d in diagonals for z in subwords)
                assert minimal == injective
                checked += 1
    print(f"{targets} graph/label targets passed rainbow selection feasibility")
    print(f"{checked} feasible supports passed the universal diagonal minimality check")


if __name__ == "__main__":
    main()
