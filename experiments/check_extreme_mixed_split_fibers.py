"""Check generator bounds for prescribed occurrence counts on the genuine split walk."""

from random import Random

from check_mixed_fibers_at_the_split_walk_boundary import passing_controls as prior_controls
from check_quiet_clone_flips import canonical
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from mixed_fibers_at_the_split_walk_boundary import SplitBoundary
from walking_after_mandatory_occurrence_splitting import SplitRows


def member(ones, width, target, radius):
    return int(0 < ones < width and abs(ones-target) <= radius)


def local_envelopes():
    """Minimize over the work flips at fixed neutral marks, including all exteriors."""
    centered = [0] * 7
    extreme = [0] * 7
    words = comparisons = marks = 0
    for d in (6, 7, 8):
        for word in range(1 << d):
            ones = word.bit_count()
            after = [(word ^ (1 << j)).bit_count() for j in range(d)]
            neutral = []
            for j in range(d):
                nxt = (j+1) % d
                if word >> j & 1 and not (word >> nxt & 1):
                    neutral.extend((j, nxt))
            words += 1
            marks += len(neutral) + d
            for target in range(1, d):
                for radius in range(7):
                    y = member(ones, d, target, radius)
                    wider = member(ones, d, target, radius+1)
                    change = [member(count, d, target, radius)-y for count in after]
                    # Each clone owns one work occurrence, so its rate in 3L is at most one.
                    drift = sum(change[j] for j in neutral) + sum(min(0, z) for z in change)
                    assert drift >= wider-17*y
                    if y:
                        centered[radius] = max(centered[radius], wider-drift)
                        if target in (1, d-1):
                            extreme[radius] = max(extreme[radius], wider-drift)
                    comparisons += 1
    assert centered == [17, 9, 9, 9, 7, 5, 3]
    assert extreme == [11, 9, 9, 9, 7, 5, 3]
    return words, marks, comparisons, centered, extreme


def literal_generator(model, bits, targets, constants, rng):
    """Compare the actual row/slot generator with the counts on a fixed target profile."""
    pads = [rng.randrange(2) for _ in range(model.sites-model.clones)]
    loss, marks = model.physical_choices(bits + pads)
    assert (loss, marks) == model.projected(bits)
    assert sum(marks.values()) == 3*loss
    values = [0] * 8
    drift = [0] * 7
    for name, fiber in model.fibers.items():
        d, target = len(fiber), targets[name]
        ones = sum(bits[v-1] for v in fiber)
        gains = sum(marks[v] for v in fiber if not bits[v-1])
        losses = sum(marks[v] for v in fiber if bits[v-1])
        for radius in range(8):
            y = member(ones, d, target, radius)
            values[radius] += y
            if radius < 7:
                drift[radius] += gains * (member(ones+1, d, target, radius)-y)
                drift[radius] += losses * (member(ones-1, d, target, radius)-y)
    assert values[6] == values[7]
    for j, bound in enumerate(constants):
        assert drift[j] >= values[j+1]-bound*values[j]
    return marks


def printed_controls(centered, extreme):
    rng = Random(99141)
    states = comparisons = registered = 0
    for k in (4, 8, 14):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        targets = [({name: 1 for name in model.fibers}, extreme),
                   ({name: len(fiber)-1 for name, fiber in model.fibers.items()}, extreme),
                   ({name: rng.randrange(1, len(fiber)) for name, fiber in model.fibers.items()},
                    centered)]
        for start in (canonical(model, k), [rng.randrange(2) for _ in range(model.clones)]):
            bits = start.copy()
            for _ in range(24):
                for profile, bounds in targets:
                    marks = literal_generator(model, bits, profile, bounds, rng)
                    comparisons += len(bounds)
                states += 1
                count = sum(marks.values())
                if not count:
                    break
                registered += count
                selected, = rng.choices(list(marks), weights=list(marks.values()))
                if selected is not None:
                    bits[selected-1] ^= 1
    return states, comparisons, registered


def passing_extremes():
    k = 128
    model = SplitRows(frontend(k, oriented_graph(k, Random(61))))
    boundary = SplitBoundary(model, k)
    # These are the five donor pairs in the earlier reproducible passing controls.
    donors = [0, 205, 1, 215, 2, 229, 4, 163, 5, 137]
    assert all(pair in boundary.arcs for pair in zip(donors[::2], donors[1::2]))
    coherent = sum(boundary.masks[2*i+1] for i in donors)
    three = coherent
    for i in donors:
        fiber = model.fibers[2*i+2]
        three |= sum(1 << (v-1) for v in (fiber[3:6] if i < k else fiber[:3]))
    both = three
    for i in donors[:2]:
        fiber = model.fibers[2*i+2]
        both &= ~boundary.masks[2*i+2]
        both |= sum(1 << (v-1) for v in (fiber[1:] if i < k else fiber[:1]))
    scores, earlier = [], []
    for word in (coherent, three, both):
        bits = [(word >> j) & 1 for j in range(model.sites)]
        failed, marks = model.physical_choices(bits)
        assert (failed, marks) == model.projected(bits[:model.clones])
        counts = boundary.read(word)
        ones = sum((word & m).bit_count() == 1 for m in boundary.masks.values())
        zeros = sum((m & ~word).bit_count() == 1 for m in boundary.masks.values())
        scores.append((failed, ones, zeros, counts.depth_two, counts.depth_three))
        earlier.append((failed, counts.cut, counts.core_mixed, counts.depth_three))
        assert failed < k//2 and counts.active == len(donors)
    assert earlier[:2] == prior_controls()
    assert scores == [(20, 0, 0, 0, 0), (30, 0, 0, 10, 10), (31, 1, 1, 8, 8)]
    return scores


if __name__ == '__main__':
    result = local_envelopes()
    print('Local words, marks, target windows and sharp envelope constants', result)
    print('Printed states, drift comparisons and registered choices', printed_controls(*result[-2:]))
    print('Passing losses, singletons of each sign and deeper counts', passing_extremes())
