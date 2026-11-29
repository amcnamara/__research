"""Verify the first-departure inequality in both orientations on the printed torus."""

from fractions import Fraction as Q
from random import Random

from sampler_cut_mixtures import mgg_edges


def prefix_control():
    rng = Random(6213103)
    count = ordinary = charged = 0
    for side in (12, 24, 36):
        size = side**2
        graph = [[] for _ in range(size)]
        for i, j in mgg_edges(side):
            graph[i].append(j)
            graph[j].append(i)
        for bit in (0, 1):
            for error_period in (7, 13, 31, 127):
                disagree = set(rng.sample(range(size), size//100))
                word = [int(i in disagree) ^ bit for i in range(size)]
                visited = set(disagree)
                seeds = len(visited)
                internal = sum(i in visited and j in visited for i, j in mgg_edges(side))
                for step in range(10*size):
                    i = rng.randrange(size)
                    current = sum(word[j] != bit for j in graph[i])
                    forced = step % error_period == 0
                    value = (1-bit if forced or 2*current > len(graph[i]) else
                             bit if 2*current < len(graph[i]) else rng.randrange(2))
                    if value != bit and i not in visited:
                        earlier = sum(j in visited for j in graph[i])
                        if len(graph[i]) < 8 or current < 4:
                            seeds += 1
                            charged += 1
                        else:
                            ordinary += 1
                            assert earlier >= 4
                        internal += earlier
                        visited.add(i)
                        assert 4*(len(visited)-seeds) <= internal
                        if len(visited)*2 <= size:
                            assert 5*internal <= 19*len(visited)
                            assert len(visited) <= 20*seeds
                    word[i] = value
                    count += 1
    assert ordinary and charged
    return count, ordinary, charged


def parameters():
    checks = 0
    for gamma in (Q(1, 2), Q(1, 8), Q(1, 3500), Q(1, 10**9), Q(1, 2**512)):
        beta = Q(1, 450)
        q = beta*gamma/20000
        delta = q/100
        assert 20*(delta+2*gamma*Q(1, 10**30)) < q
        assert Q(1, 4)+Q(54, 1000)+6*beta/1000 < Q(305, 1000)
        assert 169000*Q(27, 100)/342 > 133
        # e^x >= x^3/6 prices both the first-departure window and its warm-up.
        log_wait_upper = 2700*(8/gamma)+1
        assert gamma*2*(133/gamma)**3/6 > log_wait_upper+3
        checks += 4
    return checks


if __name__ == "__main__":
    print("Selector updates, four-neighbor first departures and charged seeds",
          prefix_control())
    print("Native margins and holding-window comparisons", parameters())
