"""Exhaustively check the minimum size of universal and single-exception three-logical ports."""
from symplectic_shore_compression import logical_quotient
from shortened_css_readouts import legal, q, span, symp


def reachable(m, generators):
    K = span(generators)
    assert len(K) == 1 << (m-3)
    assert all(not q(k, m) for k in K)
    assert all(not symp(k, w, m) for k in K for w in K)
    classes, values = logical_quotient(0, K, m)
    assert len(classes) == 64 and values.count(0) == 36
    positive = [C for C in classes if any(legal(w, m) for w in C)]
    return len(positive)


if __name__ == '__main__':
    a = reachable(3, [])
    four = [reachable(4, [(1 << s)-1]) for s in range(1, 5)]
    witnesses = [reachable(5, list(K)) for K in ((368, 700), (375, 554))]
    assert a == 27 and four == [27, 27, 30, 33] and witnesses == [35, 36]
    print('three-site table, all four-site support types, five-site representatives', a, four, witnesses)
