"""Check the geometric and marked-clock inequalities on printed heavy and sparse words."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_quiet_clone_flips import canonical
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from mixed_fibers_at_the_split_walk_boundary import SplitBoundary
from walking_after_mandatory_occurrence_splitting import SplitRows


def local_controls():
    states = marks = 0
    for d in (6, 7, 8):
        for x in range(1 << d):
            depth = min(x.bit_count(), d-x.bit_count())
            neutral = []
            for i in range(d):
                j = (i+1) % d
                if x >> i & 1 and not x >> j & 1:
                    neutral.extend((x ^ (1 << i), x ^ (1 << j)))
            worst_work = [x ^ (1 << i) for i in range(d)]
            def depths(words):
                return [min(w.bit_count(), d-w.bit_count()) for w in words]
            n, w = depths(neutral), depths(worst_work)
            if depth:
                assert n.count(0) + w.count(0) <= 2
            if depth == 1:
                assert n.count(2) >= 1
                assert n.count(2) + w.count(2) <= 8
            if depth == 2:
                assert n.count(1) + w.count(1) <= 4
                assert n.count(3) >= 1
            if depth == 3:
                assert n.count(2) + w.count(2) <= 12
            states += 1
            marks += len(n)+len(w)
    return states, marks


def check_geometry(model, obs, x, expansion=False):
    z, g = obs.literal_generator(x)
    w1, wu, w2 = z.charges(obs.k)
    assert g['core_mixed'] - F(3, 10)*g['cut'] + 8*w1 >= 0
    if expansion:
        assert g['core_mixed'] - F(1, 14)*g['small'] + F(55, 7)*wu >= 0
    assert g['all_mixed'] - F(3, 10)*g['pinned_or_guard'] - F(1, 5)*g['cut'] + F(49, 5)*w2 >= 0
    assert z.work <= 8*z.pinned_or_guard + 2*z.cut + 4*z.core_mixed
    assert g['all_mixed'] <= 3*z.work
    assert g['depth_two'] >= z.all_mixed-5*z.depth_two
    assert g['depth_two'] <= 8*z.all_mixed
    assert g['depth_three'] >= z.depth_two-13*z.depth_three
    return sum(obs.model.projected([(x >> j) & 1 for j in range(model.clones)])[1].values())


def cut_changes():
    count = 0
    for incoming, outgoing, was_active in product(range(3), range(3), range(2)):
        old = incoming if not was_active else 2-outgoing
        new = 2-outgoing if not was_active else incoming
        assert abs(new-old) <= 2
        if not was_active and incoming:
            assert new-old <= 1
        count += 1
    return count


def printed_controls():
    rng = Random(271841)
    states = marks = 0
    for k in (4, 8, 14):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        obs = SplitBoundary(model, k)
        maxword = (1 << model.clones)-1
        start = sum(bit << i for i, bit in enumerate(canonical(model, k)[:model.clones]))
        words = [0, maxword, start]
        for _ in range(18):
            words.append(rng.getrandbits(model.clones))
            chosen = [m for m in obs.masks.values() if rng.randrange(4) == 0]
            coherent = sum(chosen)
            words.append(coherent)
            words.append(coherent ^ (1 << rng.randrange(model.clones)))
        if k == 4:
            for sites in range(1 << (2*k)):
                active = {i for i in range(2*k) if sites >> i & 1}
                cut = sum(a in active and b not in active for a, b in obs.arcs)
                assert 5*cut >= min(len(active), 2*k-len(active))
        for x in words:
            marks += check_geometry(model, obs, x, k == 4)
            states += 1
        st = obs.read(start)
        assert (st.active, st.cut, st.core_mixed, st.all_mixed) == (2*k, 0, 4*k, 7*k)
        assert st.depth_two == 7*k and st.depth_three >= 2*k
    return states, marks


def passing_controls():
    k = 128
    model = SplitRows(frontend(k, oriented_graph(k, Random(61))))
    obs = SplitBoundary(model, k)
    used = set()
    donors = []
    for u, v in obs.arcs:
        if u >= k or {u, v} & used:
            continue
        occupied = {u, v} | {b for a, b in obs.arcs if a in (u, v)}
        if occupied & used:
            continue
        donors.extend((u, v))
        used.update(occupied)
        if len(donors) == 10:
            break
    x = sum(obs.masks[2*i+1] for i in donors)
    y = x
    for i in donors:
        slots = (3, 4, 5) if i < k else (0, 1, 2)
        y |= sum(1 << (model.fibers[2*i+2][j]-1) for j in slots)
    scores = []
    for word in (x, y):
        z = obs.read(word)
        native = model.projected([(word >> j)&1 for j in range(model.clones)])[0]
        assert native < k/2 and z.active == len(donors)
        scores.append((native, z.cut, z.core_mixed, z.depth_three))
    assert obs.read(x).charges(k)[0] < 0
    assert min(obs.read(y).charges(k)) >= 0
    return scores


if __name__ == '__main__':
    print("Local words and potential marks", local_controls())
    print("Cut updates", cut_changes())
    print("Complete printed states and marked outcomes", printed_controls())
    print("Coherent and three-minority passing controls", passing_controls())
