"""A single access to the known-order compiler output suffices for the sign."""
from collections import Counter
from check_high_order_marker_marginals_on_linear_prism_colors import connect, piece
from hidden_walsh_query_on_the_colored_matched_prism import hidden_piece


def sign_sites(m):
    """Zero-based addresses and the target color on sign one."""
    b = 2*(5*m-1)
    cells = 162*(7*m+2)
    start = 54*(2*m+3)
    v = 9*cells
    q = cells + 3*start
    link = 2 + 3*v + 3*q
    yes = start + 18*b + 9*(b-1)
    return 3*start, q, link, yes


def direct_sign(m, *, edges=None, successor=None, links=None):
    """One index access to any of three public arrays in their compiler order."""
    first, q, link, yes = sign_sites(m)
    cells = 162*(7*m+2)
    if edges is not None:
        color = edges[first][2]
    else:
        if successor is not None:
            third = successor[q]
        else:
            u, _, _ = links[link]
            side = 2*((3+27*cells+5)//6)
            edge = (u-2*side)//12
            third, spare = divmod(edge-4, 6)
            assert not spare
        color = (third-2*cells)//3
    return int(color == yes)


class OneRead:
    def __init__(self, sequence):
        self.data = sequence
        self.read = []

    def __getitem__(self, i):
        assert not self.read
        self.read.append(i)
        return self.data[i]


def floor_pair(m, links, trit, coin):
    """A fair trit and a fair bit give an exact pair from the ideal floor."""
    if trit not in (0, 1, 2) or coin not in (0, 1):
        raise ValueError("one trit and one bit")
    flag = direct_sign(m, links=links)
    return coin, coin ^ int(not flag and trit != 0)


def check(m, support, physical):
    left, holes = piece(m, None)
    controls = []
    first, q, link, yes = sign_sites(m)
    for sign in (0, 1):
        right, check_holes = hidden_piece(m, support, sign)
        assert holes == check_holes
        edges, split = connect(left, right, holes)
        prog = split.program
        assert len(edges) == prog.m and prog.successor[first] == q
        # The order inferred by ReceivedJoin from the final program.
        triple = (first//3, (q-prog.m)//3, (prog.successor[q]-2*prog.m)//3)
        assert edges[first] == triple and int(triple[2]==yes) == sign
        for arg, data, target in (("edges", edges, first), ("successor", prog.successor, q)):
            access = OneRead(data)
            assert direct_sign(m, **{arg: access}) == sign
            assert access.read == [target]
        if physical:
            job = prog.prism()
            assert len(job.checks) == 2+36*prog.m
            access = OneRead(job.checks)
            assert direct_sign(m, links=access) == sign and access.read == [link]
            pairs = Counter(floor_pair(m, OneRead(job.checks), j, b)
                            for j in range(3) for b in range(2))
            assert pairs == ({(0,0):3,(1,1):3} if sign else
                             {(0,0):1,(1,1):1,(0,1):2,(1,0):2})
            controls.append((*job.checks[link], job.probe))
            print('m, support, sign, links, address, actual link', m, support, sign,
                  len(job.checks), link, job.checks[link], flush=True)
            del job
    if physical:
        one, two = controls
        assert one[0] != two[0] and one[1:] == two[1:]


if __name__ == "__main__":
    check(2, 3, True)
    check(3, 5, True)
    check(4, 11, False)
    check(4, 6, False)
    print("Both signs recovered with one read on each numbered layout.")
