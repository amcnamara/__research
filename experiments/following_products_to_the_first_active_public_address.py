"""A perfect parity after following nonlinear tables on the exterior.

Rows and literal positions may be permuted. The diagnostic budget can
truncate the gate expansion, independently of any guess of a solution.
"""

from dataclasses import dataclass
from adding_a_local_correction_to_a_public_parity import Cut, parity
from choosing_the_parity_after_shuffling_every_address import separate
from filtering_the_public_prefix_before_choosing_its_difference import impose,solve
from one_corrected_parity_on_all_active_dummy_pairs import (
    Observations, degree_cap, low_weights,
)
from reading_a_parity_without_an_anchored_public_word import chart
from removing_hidden_products_and_periods_of_the_public_diagonal import (
    definitions, linearize, reduced, packed,
)


def substitute(P,active,height):
    """Use a fresh computation tree for each bit, with shared affine leaves."""
    form = linearize(P)
    graph = {}
    for v,t in zip(P.sites,definitions(P,form,P.sites),strict=True):
        if len(t)==3 and form[v]>>1:
            a,b,p=t
            graph[form[v]>>1] = a,b,p^(15*(form[v]&1))
    leaves = []
    count = 0

    def grow(v,h):
        nonlocal count
        i = v>>1
        if not h or i not in graph:
            leaves.append(i)
            return (v,)
        a,b,t = graph[i]
        count += 1
        return grow(a,h-1),grow(b,h-1),t^(15*(v&1))

    def at(t,s):
        if len(t)==1:
            return parity(t[0]&s)
        a,b,tab=t
        return (tab>>(at(a,s)+2*at(b,s)))&1

    outputs = [grow(form[v],height) for v in active]
    columns = reduced(len(leaves),leaves)
    def point(z):
        seed = 1 | sum(((z>>i)&1)<<(1+c) for i,c in enumerate(columns))
        return sum(at(t,seed)<<j for j,t in enumerate(outputs))
    return len(columns),point,count


@dataclass
class GateTest:
    loops: tuple
    rank: int
    gates: int
    probes: int
    changed: frozenset
    answer: Cut | None


def read(n,H,limit=None):
    cut = separate(n,H)
    if not cut:
        return
    d,sites,active = cut
    if d<4 or d>2*n.bit_length()**2 or d&(d-1):
        return
    a = 2*(d.bit_length()+1)
    height = (a-1).bit_length()
    if limit is not None:
        height = min(max(0,limit),height)
    active = sorted(active)
    try:
        obs = Observations(n,H,sites)
    except ValueError:
        return
    loops = chart(n,H)[1]
    loops = tuple(loops[i,i] for i in range(d))
    r,point,uses = substitute(obs.test,active,height)
    slots = [obs.test.sites.index(t) for t in active]
    obs.test.rows = {}
    changes = set()
    probes = 0
    degree = (1<<height)*degree_cap(d,2*d**3)
    for u in low_weights([1<<i for i in range(r)],2*degree):
        probes += 1
        q = point(u)
        c = sum(((q>>i)&1)<<j for i,j in enumerate(slots))
        z = obs.pair(c)
        if not z:
            return
        changes.add(packed(z[0]^z[1],loops))
    rows = {}
    try:
        for z in changes-{0}:
            impose(rows,z,1)
        p = solve(rows,0)
        ans = Cut(sum(((p>>j)&1)<<(t-1) for j,t in enumerate(loops)),(),0)
    except ValueError:
        ans = None
    return GateTest(loops,r,uses,probes,frozenset(changes),ans)


def choose(n,H,bits):
    cert = read(n,H)
    if cert and cert.answer is not None:
        return cert.answer
    return Cut(bits(n),(),0)
