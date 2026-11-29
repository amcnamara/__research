"""Compare labelled rows and the count transcript on joint microscopic histories."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod
from random import Random

from conditional_lane_laws_on_the_split_walk import LaneCountFilter
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from passive_packet_perfect_sample import weighted_index
from split_core_passage_transcript import loss_at, row_test
from walking_after_mandatory_occurrence_splitting import SplitRows


class LiteralClock:
    def __init__(self, model, graph):
        self.graph = graph
        self.tests = [(row, row_test(row)) for row in model.effective]
        self.losses = tuple(test for _, test in self.tests)

    def ticks(self, word, owner, exposed):
        idle = 0
        for index in self.graph.owned[owner]:
            row, (mask, forbidden) = self.tests[index]
            if word & mask != forbidden:
                idle += 3
                continue
            for lit in row:
                v = abs(lit)
                site, bit = self.graph.position[v]
                d = self.graph.width[site]
                if bit < 2*d or exposed:
                    slot = bit % d if bit < 2*d else bit-d
                    label = (1, site, slot, 1 if lit > 0 else -1)
                else:
                    label = (1, -1, -1, 0)
                yield label, word ^ (1 << (v-1)), 1
            if len(row) == 2:
                yield (1, -1, -1, 0), word, 1
        if idle:
            yield (0, -1, -1, 0), word, idle

    def branch(self, joint, owner, exposed):
        result = defaultdict(Counter)
        for word, mass in joint.items():
            for label, child, count in self.ticks(word, owner, exposed):
                result[label][child] += mass*count
        return result


def compare_joint(observer, literal, joint, rng):
    graph = observer.topology
    joint_total = sum(joint.values())
    filtered_total = prod(sum(w.values()) for w in observer.weights)
    assert len(joint) == prod(len(w) for w in observer.weights)
    truth = Counter()
    for word, weight in joint.items():
        local = [sum(((word >> (v-1)) & 1) << j for j, v in enumerate(names)) for names in graph.names]
        assert weight*filtered_total == joint_total * prod(w[x] for w, x in zip(observer.weights, local))
        truth[loss_at(literal.losses, word)] += weight
    computed, total = observer.loss_counts()
    assert {f: F(w, total) for f, w in computed.items()} == {f: F(w, joint_total) for f, w in truth.items()}
    threshold = rng.randrange(max(truth)+2)
    assert observer.pass_probability(threshold) == F(sum(w for f, w in truth.items() if f < threshold), joint_total)
    sampled = sum(bit << i for i, bit in enumerate(observer.draw_clones(rng)))
    assert sampled in joint


def random_prefixes():
    rng = Random(192013)
    k = 4
    model = SplitRows(frontend(k, oriented_graph(k, rng)))
    atoms = labels = 0
    largest = 0
    for exposed in (True, False):
        for _ in range(12):
            bits = [rng.randrange(2) for _ in range(model.clones)]
            observer = LaneCountFilter(model, k, bits, expose_auxiliary=exposed)
            literal = LiteralClock(model, observer.topology)
            joint = {sum(bit << i for i, bit in enumerate(bits)): 1}
            for tick in range(18):
                owner = rng.randrange(2*k)
                branches = literal.branch(joint, owner, exposed)
                raw = observer.outcomes(owner)
                assert set(raw) == set(branches)
                true_weights = {label: sum(d.values()) for label, d in branches.items()}
                weights = {label: sum(dist.values()) for label, dist in raw.items()}
                for label in raw:
                    assert F(weights[label], sum(weights.values())) == F(true_weights[label], sum(true_weights.values()))
                labels += len(branches)
                candidates = [label for label, dist in branches.items() if len(dist) <= 100]
                if not candidates:
                    break
                if tick % 3 == 0:
                    label = max(candidates, key=lambda x: len(branches[x]))
                else:
                    label = candidates[weighted_index([true_weights[x] for x in candidates], rng)]
                expected = F(true_weights[label], sum(true_weights.values()))
                assert observer.observe(owner, label) == expected
                joint = branches[label]
                compare_joint(observer, literal, joint, rng)
                atoms += len(joint)
                largest = max(largest, len(joint))
    return labels, atoms, largest


def omitted_owner():
    k = 4
    model = SplitRows(frontend(k, oriented_graph(k, Random(33872))))
    checked = 0
    for source in (0, k):
        empty = [0]*model.clones
        graph = LaneCountFilter(model, k, empty).topology
        tail, dest, j = graph.outgoing[source][0]
        d, width = graph.width[source], graph.width[dest]
        position = tail % d
        bits = empty.copy()
        for lane in (0, 1):
            bits[graph.names[source][(position-1) % d+lane*d]-1] = 1
        bits[graph.names[dest][(j-1) % width]-1] = 1
        first = (1, source, position, 1)
        rise = (1, dest, j, 1)
        for exposed in (False, True):
            filter0 = LaneCountFilter(model, k, bits, expose_auxiliary=exposed)
            literal = LiteralClock(model, filter0.topology)
            word = sum(b << i for i, b in enumerate(bits))
            joint = literal.branch({word: 1}, source, exposed)[first]
            assert len(joint) == 2
            assert filter0.observe(source, first) == F(2, 3*len(graph.owned[source]))
            both = Counter()
            for owner in range(2*k):
                distribution = literal.branch(joint, owner, exposed).get(rise)
                if not distribution:
                    continue
                assert owner in (source, dest)
                # Counts here are unnormalized marks across the uniformly sampled effective rows.
                for outcome, mass in distribution.items():
                    u = (outcome >> (graph.names[source][tail]-1)) & 1
                    b = (outcome >> (graph.names[dest][j+width]-1)) & 1
                    both[u, b] += mass
                observed = LaneCountFilter(model, k, bits, expose_auxiliary=exposed)
                observed.observe(source, first)
                observed.observe(owner, rise)
                compare_joint(observed, literal, distribution, Random(4711))
                checked += 1
            assert both == {(0, 0): 1, (1, 0): 2, (1, 1): 1}
    return checked


def honest_draws():
    rng = Random(41918)
    k = 8
    model = SplitRows(frontend(k, oriented_graph(k, rng)))
    # Start with the actual canonical clone values represented by the printed zero.
    from active_core_sets_on_the_split_expander import EXPECTED
    bits = [0]*model.clones
    for old, fiber in model.fibers.items():
        role = 0 if old <= 2*k else 1 if old <= 4*k else 2+(old-4*k-1) % 3
        for j, v in enumerate(fiber):
            bits[v-1] = int(EXPECTED[role][j])
    ticks = registered = 0
    for exposed in (True, False):
        observer = LaneCountFilter(model, k, bits, expose_auxiliary=exposed)
        assert observer.pass_probability(k//2) == 0
        for _ in range(24 if not exposed else 384):
            _, label = observer.draw_tick(rng)
            registered += label[0]
            ticks += 1
        sampled = observer.draw_clones(rng)
        histogram, _ = observer.loss_counts()
        true_loss = sum(not any(sampled[abs(v)-1] ^ (v < 0) for v in row) for row in model.effective)
        assert true_loss in histogram
    return ticks, registered


if __name__ == "__main__":
    print("public label probabilities, full hidden atoms, largest joint check", *random_prefixes())
    print("factorized owner branches on the ambiguous birth", omitted_owner())
    print("sampled canonical ticks and genuine registered outcomes", *honest_draws())
