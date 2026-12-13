"""The components of anonymous five-color plane records on the paired promise.

Only affine forms and the marker enter. Bit zero of each form is constant.
The optional compiled join merely suggests tuples, which are rechecked in full.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from subprocess import run

import networkx as nx

from paired_token_banks_from_the_normalized_diagonal_alone import paired_received


def splits(terminals, unmated, points, joiner=None):
    """All identities X = P + Q + S with P and Q distinct repeated forms."""
    if joiner is None or len(points) > 65535 or max(len(terminals),len(unmated)) >= 2**31:
        for p,q in combinations(points,2):
            v = p^q
            for x in terminals:
                if x^v in unmated:
                    yield x,p,q
        return

    # The small replay uses a two-pair join on low bits. No randomness or
    # injectivity is needed for correctness, even on a fingerprint collision.
    xs,ss,ps = map(sorted,(terminals,unmated,points))
    values = (str(v & ((1<<64)-1)) for group in (xs,ss,ps) for v in group)
    data = f"{len(xs)} {len(ss)} {len(ps)}\n" + " ".join(values)
    out = run([joiner],input=data,text=True,capture_output=True,check=True)
    for line in out.stdout.splitlines():
        i,j,a,b = map(int,line.split())
        x,s,p,q = xs[i],ss[j],ps[a],ps[b]
        if p != q and x^s == p^q:
            yield x,p,q


@dataclass(frozen=True)
class Partition:
    """Parts are tuples of numbered signed labels. Part zero holds the marker."""
    parts: tuple
    flipped: bool
    kappa: int
    trials: tuple

    def tests(self,values,trial):
        """Test extension of the given values on the representative labels."""
        b,_,accepted = self.trials[trial]
        counts = tuple(sum(values[i]==s for i,s in group) for group in self.parts)
        offset = 43 + b + self.kappa if self.flipped else -b-self.kappa
        residual = (counts[0]-offset,) + counts[1:]
        return counts, sum(counts) in accepted, tuple(
            tuple(t%q for t in residual) for q in (3,5))

    def extends(self,values,trial):
        _,aggregate,residues = self.tests(values,trial)
        return aggregate and all(not any(r) for r in residues)

    def fill(self,pins,trial,*,moduli=(3,5)):
        """Extend partial readings of representatives to all representatives.

        The aggregate test is always on. Passing only one modulus is the
        weaker comparison, not a promise of full physical extendibility.
        """
        labels = {i for g in self.parts for i,_ in g}
        if not labels.issuperset(pins) or set(pins.values())-{0,1}:
            raise ValueError("expected a partial assignment on the returned labels")
        if set(moduli)-{3,5}:
            raise ValueError("unknown prime")
        b,_,accepted = self.trials[trial]
        if not accepted:
            return None
        charge = b+self.kappa
        offset = 43+charge if self.flipped else -charge
        baseline = 15+13*(self.kappa^self.flipped)
        pinned = [sum(i in pins for i,_ in part) for part in self.parts]
        order = sorted(range(len(self.parts)),key=lambda j:-pinned[j])
        totals = {0:()}
        for j in order:
            part = self.parts[j]
            lo = sum(pins.get(i)==s for i,s in part)
            hi = lo + len(part)-pinned[j]
            options = [v for v in range(lo,hi+1)
                       if all((v-(0 if j else offset))%q==0 for q in moduli)]
            options.sort(key=lambda v:abs(v-(15 if j else baseline)))
            layer = {}
            for total,history in totals.items():
                for v in options:
                    layer.setdefault(total+v,history+((j,v-lo),))
            totals = layer
        for total in accepted:
            if total in totals:
                values = dict(pins)
                for j,need in totals[total]:
                    for i,s in self.parts[j]:
                        if i not in values:
                            values[i] = s if need else s^1
                            need -= int(need>0)
                    assert not need
                return values
        return None


def recover(forms,marker,*,joiner=None,stats=None):
    """Recover the parts, each modulo-three and modulo-five equation and total."""
    trace = {}
    kappa,terms,_,_,_,_,answer = paired_received(forms,marker,evidence=trace)
    ends = trace['terminals']
    unmated = trace['unmated']
    p = Counter(forms)
    pts = {v for v in unmated if p[v]>=4}

    g = nx.Graph()
    g.add_nodes_from(ends)
    found = 0
    for x,a,b in splits(ends,unmated,pts,joiner):
        found += 1
        g.add_edge(x,a)
        g.add_edge(x,b)
    if stats is not None:
        stats.update(splits=found, ends=len(ends), candidates=len(pts),
                     arcs=g.number_of_edges(),
                     before=sorted(len(c&ends) for c in nx.connected_components(g)))
    g.add_edges_from(trace['shifts'].values())
    blocks = list(nx.connected_components(g))
    if stats is not None:
        stats['after'] = sorted(len(c&ends) for c in blocks)
    root = trace['shifts'][marker][0]
    blocks.sort(key=lambda c:(root not in c, min(c)))
    where = {v:i for i,block in enumerate(blocks) for v in block}
    groups = [[] for _ in blocks]
    for t in terms:
        a,b = trace['shifts'][forms[t[0]]]
        assert where[a]==where[b]
        groups[where[a]].append(t)
    assert len(groups[0])==43 and all(len(part)==30 for part in groups[1:])
    groups = tuple(tuple(part) for part in groups)
    k = (len(terms)-13)//2
    correct, = [v for _,_,accepted in answer.values() for v in accepted]
    flipped = correct != k+13*kappa
    return Partition(groups,flipped,kappa,tuple(answer[t] for t in range(2)))
