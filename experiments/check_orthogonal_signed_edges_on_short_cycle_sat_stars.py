"""Orthogonal signed circulant edges with a SAT plant on the original two printers."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from sys import argv
from tempfile import TemporaryDirectory

import networkx as nx
import numpy as np

from check_one_shore_majorities_on_numbered_sat_stars import score_received
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from one_shore_majorities_on_numbered_sat_stars import ShoreMajority
from packed_numbered_words_on_physical_sat_conflicts import PackedNative


def transport(k, alpha, beta, shift):
    # H diag(1,z) H ... diag(1,z^(2^(k-2))) H, with a final left sign change.
    internal = [(shift>>j)&1 for j in range(k-1)]
    bits = [alpha, *internal, beta]
    return alpha ^ (sum(a*b for a,b in zip(bits,bits[1:])) % 2)


def forcing_marks():
    marks = {}
    for j,b in ((0,0),(15,1)):
        for (x,z),shift in zip(product((0,1),repeat=2),(0,1,3,2)):
            assert shift%2 == x^z
            marks[0,0,shift,b,j] = x
            marks[1,0,shift,b,j] = z
    # Four distinct pivots forbid the four assignments on two actual left sites.
    for (x,z),(beta,shift) in zip(product((0,1), repeat=2),product((0,1),(0,2))):
        marks[1,beta,shift,3,4] = x
        marks[1,beta,shift,3,16] = z
    # Four further pivots meet two right sites with the same intercept 9.
    for (x,z),shift in zip(product((0,1), repeat=2),(0,2,3,4)):
        marks[1,0,shift,9-shift,6] = x
        marks[1,0,shift,9-shift,18] = z
    for beta in (0,1):
        marks[1,beta,0,0,5] = beta
    return marks


def sign_template(k, alpha, beta, shift, b, q, marks):
    difference = transport(k,alpha,beta,shift)
    order = list(range(30))
    if (alpha,beta,shift,b) == (0,0,0,0):
        order[1],order[15] = order[15],order[1]
    false_left = {}
    # The two banks keep their original counts of even and odd stripes after the swap.
    for bank in (0,1):
        indices = order[15*bank:15*bank+15]
        fixed = {j:marks[alpha,beta,shift,b,j] for j in indices if (alpha,beta,shift,b,j) in marks}
        if bank != b%2 and difference != (1 ^ int(b+shift>=q)):
            for j in indices:
                required = 1-j%2
                if j in fixed and fixed[j] != required:
                    raise ValueError('forced occurrence would spoil the planted clean bank')
                fixed[j] = required
        missing = [j for j in indices if j not in fixed]
        rng = Random(((((q*2+alpha)*2+beta)*(1<<(k-1))+shift)*q+b)*2+bank)
        rng.shuffle(missing)
        zeros = 7+bank - sum(value==0 for value in fixed.values())
        if not 0 <= zeros <= len(missing):
            raise ValueError('signed quota incompatible with corner marks')
        fixed.update((j,int(i>=zeros)) for i,j in enumerate(missing))
        false_left.update(fixed)
    return order, false_left, difference


def source(k=4, q=12):
    degree = 1<<k
    if k<4 or k%2 or q<max(10,degree//2):
        raise ValueError('expected even k >= 4 and a stripe width of at least max(10, D/2)')
    n = 30*q
    marks = forcing_marks()
    templates = []
    for b, shift, alpha, beta in product(range(q),range(degree//2),(1,0),(0,1)):
        order, left_signs, difference = sign_template(k,alpha,beta,shift,b,q,marks)
        slots = []
        for j in order:
            i = j*q+b
            target = (i+shift)%n
            u = 1+alpha*n+i
            v = 1+(2+beta)*n+target
            x = left_signs[j]
            y = 1^difference^x
            slots.extend(((-1)**x*u, (-1)**y*v))
        templates.append((len(templates),tuple(slots)))
    return ordinary_rows(templates)


def algebra():
    count = 0
    for k in (4,6,8):
        h = 1<<(k-1)
        signs = np.array([[[(-1)**transport(k,a,b,d) for d in range(h)] for b in (0,1)]
                          for a in (0,1)], dtype=np.int64)
        assert np.sum(signs) == 0
        for a,c in product((0,1),repeat=2):
            coeffs = sum(np.correlate(signs[a,b],signs[c,b],mode='full') for b in (0,1))
            expected = np.zeros_like(coeffs)
            expected[h-1] = int(a==c)*(1<<k)
            assert np.array_equal(coeffs,expected)
            count += len(coeffs)
    # Check selected signed atoms without materializing the full degree-262144 files.
    k = 18
    marks = forcing_marks()
    for a,beta,shift,b in product((0,1),(0,1),(0,1,2,3,65531,131071),(0,1,2,262143)):
        order, left, d = sign_template(k,a,beta,shift,b,262144,marks)
        for bank in (0,1):
            positions = order[15*bank:15*bank+15]
            assert sum(left[j]==0 for j in positions) == 7+bank
            if bank!=b%2:
                for j in positions:
                    old = j%2
                    other = 1^old^int(b+shift>=262144)
                    assert (old,other)!=(left[j],1^d^left[j])
    for a,beta,shift,b,j in marks:
        order,left,d = sign_template(k,a,beta,shift,b,262144,marks)
        assert left[j] == marks[a,beta,shift,b,j]
    print('Matrix autocorrelation coefficients',count,'large-degree signed templates',96,
          'explicit signed pins',len(marks),flush=True)


def planted_control(raw,q):
    n = 30*q
    exterior = {1+side*n+i: (i//q%2)^int(side>=2) for side,i in product(range(4),range(n))}
    word = optimal_word(raw,exterior)
    assert all(any(word[abs(v)] != (v<0) for v in row) for row in raw)
    # Grant the two cheap binary controls using the pivot and one whole exterior shore.
    for index in (1,2):
        rows = [(p,(a,b)[index-1]) for p,a,b in raw]
        sites = {abs(v) for row in rows for v in row}
        assert named_two_sat(sites,rows) is None
    counts = Counter(1^int(a<0)^int(b<0) for _,a,b in raw)
    assert counts[0] == counts[1] == len(raw)//2
    print('Planted loss 0; both one-endpoint binary projections inconsistent.',flush=True)


def gaussian_menu(path, trials=32):
    """Grant both orientations and select the best two returned costs before native completion."""
    wire = PackedNative(path)
    raw = wire.raw.rows
    graph = ShoreMajority(raw).graph
    pieces = nx.bipartite.color(graph)
    rng = Random(317409)
    best = None
    for color in (0,1):
        roots = sorted(v for v in graph if pieces[v]==color)
        voted = sorted(set(graph)-set(roots))
        for _ in range(trials):
            normals = {u:rng.gauss(0,1) for u in roots}
            bits = {u:int(z>0) for u,z in normals.items()}
            for v in voted:
                bits[v] = int(sum((-1)**data['difference']*normals[u] for u,data in graph[v].items())>0)
            costs = []
            for flip in (0,1):
                word = optimal_word(raw,{u:z^flip for u,z in bits.items()})
                costs.append(sum(all(word[abs(v)]==(v<0) for v in row) for row in raw))
            key = max(costs), sum(costs)
            if best is None or key<best[0]:
                best = key, bits, tuple(costs)
    _, bits, costs = best
    actual = tuple(wire.word(bits,flip)[0].score(wire.rows) for flip in (0,1))
    assert actual == costs
    print('Best signed Gaussian among',2*trials,'on',path.name,actual,flush=True)
    return actual


def native(folder):
    raw = source()
    planted_control(raw,12)
    path = Path(folder)
    expected = {'conditional majority':(313,321), 'fresh signed Gaussian':(853,887),
                'fresh signed majority':(802,811), 'unsigned bipartition':(1344,1344),
                'independent':(368,491), 'reverse independent':(430,395), 'constant':(1344,1344),
                'bank':(769,660), 'full signed fork':(1344,1344)}
    digests = ('12de024b74c9f0eaef38b3fcf1978613dc315b7af529afa4c0283111f5195b9c',
               '6844ed119564f0eb06a302788ac7c4086d05867efdbc08d16c6b2d6e1eb917ad')
    all_scores = []
    for decorated in (False,True):
        name = path/('orthogonal-decorated.rows' if decorated else 'orthogonal-bare.rows')
        assert write_native(name,raw,decorated) == digests[int(decorated)]
        result = score_received(name,constant_per_pivot=F(7,2),expected=expected)
        assert result['unsigned bipartition'] == result['constant']
        selected = gaussian_menu(name)
        assert selected == (828,862)
        all_scores.append((result,selected))
    assert all_scores[0] == all_scores[1]


if __name__=='__main__':
    algebra()
    if len(argv)>1:
        native(argv[1])
    else:
        with TemporaryDirectory() as folder:
            native(folder)
