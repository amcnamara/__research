"""Affine primary projections on the floor and the conditional affinity test."""

from collections import Counter
from itertools import combinations
from random import Random

from branching_on_components_of_a_received_signed_prism_guard import ComponentPair
from check_both_physical_signs_of_the_guarded_prism_replacement import two_taps
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def affine_three(words,bits):
    """Interpolate three values on distinct 12-bit words by at most two coordinates."""
    if len(words)!=3 or len(set(words))!=3:
        raise ValueError("need three distinct words")
    for k in (0,1,2):
        for at in combinations(range(12),k):
            mask = sum(1<<i for i in at)
            constants = {b^((w&mask).bit_count()&1) for w,b in zip(words,bits,strict=True)}
            if len(constants)==1:
                return constants.pop(),at
    raise ArithmeticError("interpolation failure")


def readouts(rec,g,*,native=None,whole=False):
    """Canonical zero-based coordinates unless native is supplied.

    Each returned (phase, sites) computes phase XOR parity over those sites.
    The formula agrees with its cycle bit on both floors and is total off them.
    """
    names = sorted(g.names) if whole else g.primary
    wanted = {}
    for v in names:
        slot = g.cycles[v-1][0]
        wanted[rec.labels[g.edges[3*(slot//3),slot]]] = v
    h = rec.shore
    out = {}
    for j,t in enumerate(h.tables):
        if len(t.roots)!=3:
            continue
        for i,r in enumerate(t.roots):
            if r not in h.groups:
                continue
            v = wanted.get(h.groups[r])
            if v is None or v in out:
                continue
            words = [t.words[key][0] for key in t.words]
            bits = [key[i]^h.sign[r] for key in t.words]
            phase,at = affine_three(words,bits)
            sites = []
            for k in at:
                u = h.n+12*j+k
                phase^=rec.fiber.gauge[u]
                for name in rec.fiber.bundles[u]:
                    if native is None:
                        sites.append(name)
                    else:
                        key = native.mapping[native.sites[name]]
                        phase^=int(key>0)
                        sites.append(abs(key))
            out[v] = (phase,tuple(sites))
    return tuple(out[x] for x in names)


def value(rules,bit):
    return tuple(phase^(sum(bit(j) for j in at)%2) for phase,at in rules)


def test_receiver():
    for inv in (False,True):
        a = two_taps(1,(),0,inv)[0]
        job,reader,obs,tap = carrier(a)
        rec = ReceivedJoin(reader,{},obs,tap)
        pair = ComponentPair(rec)
        g = pair.g
        canonical = readouts(rec,g,whole=True)
        named = readouts(rec,g,native=reader.native,whole=True)
        primary = readouts(rec,g)
        checks = 0
        rng = Random(595)
        for bits in (None,(0,),(1,)):
            active = g.default if bits is None else g.complete(bits)
            for _ in range(4):
                atom = rec.lift(g.lift(active),rng)
                data = atom.to_bytes((rec.fiber.ref.sites+7)//8,"little")
                def site(j):
                    return (data[j//8]>>(j%8))&1
                expected = tuple(int(v in active) for v in sorted(g.names))
                assert value(canonical,site)==expected
                # This carrier uses positive physical names.
                assert value(named,lambda j:1^site(j-1))==expected
                assert value(primary,site)==(bits or (0,))
                checks+=len(expected)
        print("tap, spins, mask widths, cycle checks",inv,rec.law.N,
              Counter(len(at) for phase,at in canonical),checks,flush=True)


def flat_tests():
    count = 0
    for d in range(3,7):
        # Every linear subspace, then every distinct translate.
        alphabet = {0}|{1<<k for k in range(d)}
        todo = [frozenset({0})]
        seen = set(todo)
        best = Counter()
        while todo:
            u = todo.pop()
            for v in range(1,1<<d):
                if v in u:
                    continue
                space = u|frozenset(x^v for x in u)
                if space not in seen:
                    seen.add(space)
                    todo.append(space)
            k = len(u).bit_length()-1
            pending = set(range(1<<d))
            while pending:
                v = next(iter(pending))
                affine = {v^x for x in u}
                pending-=affine
                hits = len(affine&alphabet)
                assert hits<=k+1 and 4*hits**2<=9*len(u)
                best[k]=max(best[k],hits)
                count+=1
        assert best=={k:k+1 for k in range(d+1)}
    print("all affine cosets through dimension six",count,flush=True)


if __name__=="__main__":
    flat_tests()
    test_receiver()
