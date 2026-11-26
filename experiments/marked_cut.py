"""Test the fiber formula on all three-vertex Max Cut inputs."""
from itertools import combinations, product


def main():
    n = 3
    possible = list(combinations(range(n), 2))
    tests = 0
    for active_edges in product((False, True), repeat=len(possible)):
        edges = [edge for edge, keep in zip(possible, active_edges) if keep]
        for copies in (1, 2, 3):
            slack = edges * copies
            for assignment in product((0, 1), repeat=n):
                crossing = [(u, v) for u, v in edges if assignment[u] != assignment[v]]
                endpoints = {i for e in crossing for i in e if assignment[i]}
                expected = 1 << (copies * len(crossing) - len(endpoints))
                actual = 0
                for switches in product((0, 1), repeat=len(slack)):
                    parities = [0] * n
                    for bit, (u, v) in zip(switches, slack):
                        if bit:
                            if assignment[u] == assignment[v]:
                                break
                            parities[u] ^= 1
                            parities[v] ^= 1
                    else:
                        if not any(a and p for a, p in zip(assignment, parities)):
                            assert sum(switches) % 2 == 0
                            actual += 1
                assert actual == expected
                tests += 1
    print(f"{tests} cut fibers and active-pin parity checks passed")


if __name__ == "__main__":
    main()
