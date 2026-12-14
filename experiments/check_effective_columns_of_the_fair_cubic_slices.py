"""Read every atom before conditioning, including the invalid ones."""
from collections import Counter

from fair_selector_mass_on_the_cubic_graph import charge, cubic, successful


def run(mix):
    lanes, b = 3, 3
    m = 2*b*lanes
    def other(j):
        if mix:
            # Lane zero can read lane two in its own group.
            return j+lanes-1
        return (j//lanes+1)*lanes+(j+1)%lanes
    guards = [(0, 1) if j >= m-lanes else
              ((1 << (j+lanes)) | (1 << other(j)), j % 2) for j in range(m)]
    columns = [1 << (j//lanes) for j in range(m)]
    groups = [sum(1 << j for j in range(h, m, lanes)) for h in range(lanes)]
    tests = [(7, 0)]
    all_pass = successful(guards, tests, columns, set(range(64)))
    result = Counter(v[2] for _, v in all_pass)
    assert set(result) == set(range(1, 64, 2))
    print("odd labels in order, denominator", 1 << m, [result[j] for j in range(1, 64, 2)])
    s = cubic(b)
    good = {k: v for k, v in result.items() if k in s}
    assert good == ({9: 3712, 23: 2744, 35: 5524, 53: 3536} if mix
                    else {9: 4288, 23: 5088, 35: 4320, 53: 5664})
    answer = charge(guards, tests, columns, s, groups, 1)
    if mix:
        assert answer[:4] == (15516, 4, 56, 5677)
        assert answer[4][2][1:] == (6, 3, 4)
    else:
        assert answer[:4] == (19360, 4, 72, 13350)
        assert all(row[1:] == (1, 3, 0) for row in answer[4])
    print("total, labels, largest fiber, kept, (deleted, slice fiber, list, nullity)", answer)


if __name__ == "__main__":
    run(False)
    run(True)
