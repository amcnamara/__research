"""Hidden signs, basis changes and zero-sum reserves on the true scaled array."""
from hashlib import sha256

import numpy as np

from deterministic_common_zeros_from_irreducible_quadratics import CheckPrint, scaled
from check_symmetric_norm_demand_blocks import tensions
from lifting_signed_demand_words_by_coordinatewise_squares import compact_lift, lift


def disguised(q, G, cut, value, rng):
    n = G.shape[1]
    U = np.eye(len(G), dtype=np.int64)
    for _ in range(3*len(G)):
        i, j = rng.choice(len(G), 2, replace=False)
        U[i] = (U[i]+U[j]) % q
    # Mix the tail basis with arbitrary reserve corrections.
    Y = U @ G
    rows = np.vstack([value+rng.integers(q, size=len(G)) @ G, Y])
    dz = rng.integers(q, size=(len(rows), cut-1))
    rows[:, :cut-1] += dz
    rows[:, cut-1] -= dz.sum(axis=1)
    order = rng.permutation(n)
    signs = rng.choice((-1, 1), size=n)
    X = (rows[:, order]*signs) % q
    dest = np.argsort(order)
    stream = list(X[1:])
    for j in range(1, cut):
        i = int(rng.integers(j))
        c = int(rng.integers(1, q))
        stream.append(((dest[i], c*signs[dest[i]]), (dest[j], -c*signs[dest[j]])))
    rng.shuffle(stream)
    return X[0], stream, order, signs

def dense(stream, q):
    n = next(len(x) for x in stream if isinstance(x, np.ndarray))
    V = np.zeros((len(stream), n), dtype=np.int64)
    for i, row in enumerate(stream):
        if isinstance(row, np.ndarray):
            V[i] = row
        else:
            for j, x in row:
                V[i, j] = x % q
    return V


def single(q, G):
    p = CheckPrint(q, G, 1, [])
    cut = p.local[0].cut
    x, rows, order, s = disguised(q, G, cut, 2, np.random.default_rng(1717+q))
    offset = np.argsort(order)
    assert p.decode((x*s)[offset]) == [2]
    for mode in ("compact", "dense"):
        if mode == "compact":
            answer = compact_lift(q, x, rows)
        else:
            V = dense(rows, q)
            # Destroy the supplied correction rows before elimination.
            i = int(np.argmax(np.count_nonzero(V, axis=1)))
            V[[0, i]] = V[[i, 0]]
            V[1:] = (V[1:]+V[0]) % q
            assert min(np.count_nonzero(V, axis=1)) > len(x)//2
            answer = lift(q, x, V)
        old = (answer.word*s)[offset] % q
        assert p.decode(old) == [2]
        assert np.all(old[cut:] == 2)
        assert answer.rank == 136 and answer.ambiguities == 0 and answer.omitted == cut
        false = old.copy()
        false[cut] = -false[cut] % q
        try:
            p.decode(false)
        except ValueError:
            pass
        else:
            raise AssertionError("wrong coordinate sign preserved every equation")
        print("one", q, mode, "initial zeros", np.count_nonzero(x == 0),
              "rank", answer.rank, "reserve", answer.omitted, "moves", answer.moves)


def paired(G):
    edges, equations = tensions(15)
    n = len(edges)*G.shape[1]
    perm = np.random.default_rng(4103).permutation(n)
    answers = []
    for q in (3, 5):
        p = CheckPrint(q, G, len(edges), equations)
        lifted = []
        preshift = []
        signed = []
        initial = []
        rng = np.random.default_rng(93471+q)
        wanted = []
        total = 0
        calls = 0
        for (i, j), block in zip(edges, p.local, strict=True):
            # A measured old unit has an arbitrary nonzero local scale.
            scale = int(rng.integers(1, q))
            direction = (j-i)*scale % q
            scalar = direction*pow(scale, -1, q) % q
            wanted.append(scalar)
            if not scalar:
                out = np.zeros(p.B, dtype=np.int64)
                lifted.append(out)
                preshift.append(out)
                signed.append(out)
                initial.append(out)
                continue
            x, rows, order, s = disguised(q, G, block.cut, scalar, rng)
            a = compact_lift(q, x, rows)
            assert a.rank == 136 and a.ambiguities == 0 and a.omitted == block.cut
            assert np.all(a.word)
            total += a.moves
            calls += 1
            inverse = np.argsort(order)
            # Undo the auxiliary input order before the common physical shuffle.
            lifted.append(((s*a.word)[inverse]) % q)
            preshift.append(((s*x)[inverse]) % q)
            signed.append(a.word[inverse])
            initial.append(x[inverse])
        assert p.decode(np.concatenate(lifted)) == wanted
        assert p.decode(np.concatenate(preshift)) == wanted
        words = [np.concatenate(u)[perm] for u in (initial, signed)]
        print("joined", q, "active", calls, "moved", total, "checks", n-p.rank,
              "sha256", sha256(words[1].astype(np.uint8)).hexdigest())
        answers.append(words)
    holes = [int(np.count_nonzero((a == 0) & (b == 0)))
             for a, b in zip(*answers, strict=True)]
    assert holes == [489045, 0]
    print("paired", n, "holes", holes)


if __name__ == "__main__":
    G, _ = scaled()
    for q in (3, 5):
        single(q, G)
    paired(G)
