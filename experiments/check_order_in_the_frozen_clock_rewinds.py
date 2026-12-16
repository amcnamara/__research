"""Signed physical rewind controls, including a blind monitored exchange.

The three-tape control reads a self-delimiting stream in the payload.
It exercises the rewind, final comparison and earlier long scan. The
asymptotic rival instead computes the stream from the input length.
No universal interpretation of a large clocked formula is used here.
"""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_frozen_column_after_last_address import field, program, put, truth

BL = 2
BITS = range(2)
WIDTH = 4


def compile_text(damage=False):
    text = "1110" + "1" * WIDTH + "0"

    def add(s, c, a, b, d, read=0, x=0, y=0, write=None):
        nonlocal text
        w, z = (a, b) if write is None else write
        text += (put(s, WIDTH) + ''.join(put(v, 2) for v in (c, a, b)) +
                 put(d, WIDTH) + ''.join(put(v, 2) for v in (c, w, z, read+1, x+1, y+1)))

    for c in BITS:
        add(0, c, BL, BL, 0, 1)
    add(0, BL, BL, BL, 3, -1)
    add(3, 1, BL, BL, 3, -1)
    add(3, 0, BL, BL, 4, -1)
    add(4, 1, BL, BL, 5, -1)
    add(5, 1, BL, BL, 1)
    add(5, 0, BL, BL, 6, -1)
    add(6, 1, BL, BL, 7, -1)
    for c in BITS:
        add(7, c, BL, BL, 6, -1, 1, 1, write=(c, c ^ int(damage and not c)))
    add(6, 0, BL, BL, 8, 0, -1)
    for a in BITS:
        add(8, 0, a, BL, 8, 0, -1)
    add(8, 0, BL, BL, 9, 0, 1, -1)
    for a in BITS:
        for b in BITS:
            add(9, 0, a, b, 9, 0, 0, -1)
            for s in (10, 11):
                add(s, 0, a, b, 11 if s == 11 or a != b else 10, 0, 1, 1)
        add(9, 0, a, BL, 10, 0, 0, 1)
    add(10, 0, BL, BL, 2)
    add(11, 0, BL, BL, 1)
    return text


def decode(text):
    start = "1110" + "1"*WIDTH + "0"
    assert text.startswith(start)
    width = 2*WIDTH + 18
    assert not (len(text)-len(start)) % width
    edges = {}
    for pos in range(len(start), len(text), width):
        y = text[pos:pos+width]
        parts = [int(y[i:i+2], 2) for i in list(range(WIDTH, WIDTH+6, 2))
                 + list(range(2*WIDTH+6, width, 2))]
        left = (int(y[:WIDTH], 2), *parts[:3])
        d = int(y[WIDTH+6:2*WIDTH+6], 2)
        edge = (*left, d, *parts[3:6], *(a-1 for a in parts[6:]))
        assert left not in edges and max(parts) <= 2 and edge[5] == edge[1]
        edges[left] = edge
    return edges


def printed(x, answer, damage=False, trailer=None):
    text = compile_text(damage)
    head = field(text) + field('10')
    block = "0" + "".join(str(a)+"1" for a in reversed(x)) + "010"
    data = block if trailer is None else "0" + trailer
    # Genuine one-step inner deterministic verdict at the first bit.
    e = program(1, answer)
    y = field(e) + field(data) + "1"*19
    assert truth(y) == answer
    n = len(y)**8
    assert n > len(head) + len(y)
    return head, y, n, decode(text)


def suffix(printing, target=None, exchange_rewind=False):
    """Construct the actual suffix, or a trace changing only A reads."""
    head, y, n, edges = printing
    prefix = [edges[0, c, BL, BL] for c in BITS]
    assert all(e[4:] == (0, e[1], BL, BL, 1, 0, 0) for e in prefix)
    pos = [n, 0, 0]
    tapes = [{}, {}]
    s, trace = 0, []
    while s not in (1, 2):
        i, j, k = pos
        assert n - len(y) <= i <= n
        c = BL if i == n else int(y[i-n])
        a, b = tapes[0].get(j, BL), tapes[1].get(k, BL)
        if target is not None and 0 <= j < len(target):
            if s in (10, 11) or (s == 8 and exchange_rewind):
                a = target[j]
        e = edges[s, c, a, b]
        trace.append(e)
        s = e[4]
        tapes[0][j], tapes[1][k] = e[6], e[7]
        pos = [i+d for i, d in zip(pos, e[-3:])]
        assert len(trace) < 10*len(y)
    assert n+2 < n+len(trace) <= (n+2)**2
    return trace


def projected(trace, track, push_direction):
    """One side kept as a stack; the other side may supply new guesses."""
    stack, expected = [], BL
    for e in trace:
        if expected is not None and e[1+track] != expected:
            return False
        direction = e[8+track]
        written = e[5+track]
        if direction == push_direction:
            stack.append(written)
            expected = None
        elif direction == -push_direction:
            expected = stack.pop() if stack else BL
        else:
            expected = written
    return True


def exact(trace, track):
    tape, i = {}, 0
    for e in trace:
        if e[1+track] != tape.get(i, BL):
            return False
        tape[i] = e[5+track]
        i += e[8+track]
    return True


def advance(q, transition, edge, count, hist):
    """Count every move in a constant run, jumping full DFA cycles only."""
    first = {}
    while count and q not in first:
        first[q] = len(first)
        hist[q, edge] += 1
        q = transition[q, edge]
        count -= 1
    if count:
        cycle = list(first)[first[q]:]
        laps, rest = divmod(count, len(cycle))
        for a in cycle:
            hist[a, edge] += laps
        for a in cycle[:rest]:
            hist[a, edge] += 1
        q = cycle[rest]
    return q


def begin(printing, transition):
    head, y, n, edges = printing
    hist = Counter()
    q = 0
    for part, count in ((head, 1), ("0", n-len(head)-len(y)), (y, 1)):
        for c in part:
            q = advance(q, transition, edges[0, int(c), BL, BL], count, hist)
    assert sum(hist.values()) == n
    return q, hist


def exchange(printing, x, width, dfa, pins):
    start, prefix = begin(printing, dfa)
    actual = suffix(printing)
    assert actual[-1][4] == 2
    first = next(i for i, e in enumerate(actual) if e[0] == 8)
    stop = first+len(x)
    # An interval between pins can contain many complete distinct blocks.
    # Avoid the first and last block, including the held A symbol at phase 9.
    q, old = start, defaultdict(list)
    cut = 0
    found = None
    for i, e in enumerate(actual):
        if i in pins:
            cut += 1
        if i not in pins and first+width <= i <= stop-width and (i-first) % width == 0:
            old[cut, q].append(i)
            if found is None and len(old[cut, q]) == 3:
                found = old[cut, q][:]
        q = dfa[q, e]
    assert found is not None
    a, b, c = found
    assert all(i < a or c <= i for i in pins)
    r = list(reversed(x))
    i, j, k = (t-first for t in (a, b, c))
    y = list(reversed(r[:i] + r[j:k] + r[i:j] + r[k:]))
    assert x != y and x[0] == y[0]
    left = suffix(printing, y)
    right = suffix(printing, y, True)
    assert left[-1][4] == right[-1][4] == 1
    assert left[:a] == right[:a] and left[c:] == right[c:]
    assert len(left) == len(right) == len(actual)
    for log, direction in ((left, 1), (right, -1)):
        assert not exact(log, 1)
        assert projected(log, 1, direction) and not projected(log, 1, -direction)
        assert exact(log, 2)
        assert all(projected(log, 2, d) for d in (-1, 1))

    def annotated(log):
        q, hist = start, prefix.copy()
        region = 0
        for t, e in enumerate(log):
            if t in pins:
                region += 1
            hist[region, q, e] += 1
            q = dfa[q, e]
        assert sum(hist.values()) == printing[2]+len(log)
        return q, hist, [(t, log[t]) for t in sorted(pins)]

    assert annotated(left) == annotated(right)
    return b-a, c-b, sum(a != b for a, b in zip(x, y))


def order_checks():
    seed = Random(71111)
    cells, pins_seen, monitors = 0, 0, 0
    for width in (7, 10):
        x = [int(c) for i in range(1 << width) for c in put(i, width)]
        printing = printed(x, 0)
        actual = suffix(printing)
        assert exact(actual, 1) and exact(actual, 2) and actual[-1][4] == 2
        for answer in BITS:
            for trailer in ("0110", "1110"):
                assert suffix(printed(x, answer, trailer=trailer))[-1][4] == 1
            for damage in BITS:
                v = printed(x, answer, damage)
                assert (suffix(v)[-1][4] == 1) == bool(damage)
        begin_rewind = next(i for i, e in enumerate(actual) if e[0] == 8)
        moved = []
        for states in (1, 2, 3, 5, 9, 17, 31):
            bound = min(12, ((1 << width)-2)//(2*states+1)-1)
            for pins in (0, bound):
                for _ in range(2):
                    dfa = {(q, e): seed.randrange(states)
                           for q in range(states) for e in printing[-1].values()}
                    marked = set(seed.sample(range(begin_rewind, begin_rewind+len(x)), pins))
                    moved.append(exchange(printing, x, width, dfa, marked))
                    monitors += 1
                    pins_seen += pins
                    cells += len(x)
        print("blocks", 1 << width, "header", len(printing[0]), "m", len(printing[1]),
              "N", printing[2], "end", printing[2]+len(actual),
              "changed rereads", min(x[2] for x in moved), max(x[2] for x in moved))
    print("monitors", monitors, "pins", pins_seen, "symbols", cells)


if __name__ == "__main__":
    order_checks()
