"""Rescore every literal of four received index-layer streams and audit the held signed origin map."""

from collections import Counter
from hashlib import file_digest
from pathlib import Path
from tempfile import TemporaryDirectory

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_hidden_index_alphabets_on_identical_numbered_sat_clauses import rescore
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from reading_old_sat_signs_from_folded_transition_entropies import signed_transition_entropy
from reading_three_index_sat_endpoint_charts_from_numbered_clauses import numbered_three_index_word, read_three_index_chart
from three_index_charts_on_signed_sat_endpoint_counts import indexed_hole_chart


DIGESTS = {
    (3,2): ('791cf047e1a2bc449cb743826c261ec3926056781c38f6cc8c685dbce2144264',
            '06fa1c9819902ad86ad35b2d7b04680cffcbaf08c28ed9ed18d37b7668b3106c'),
    (2,3): ('13d32d6e8189a2fbdc0e97f91af81eb40cccdfd794910459bd63595912964bbc',
            '9bd71ea6b5fd176407d46e75bd24be3aa78627d921cb9a9e0581e4a5a8edc0f9'),
}


def audit_source(packet, result, quantities):
    assert set(packet.core) == set(result.names) == set(result.colors)
    assert set(packet.injection)-set(packet.core) == set(result.padding_bits)
    layer = {}
    for v,(representative,offset) in result.names.items():
        original,index,g = packet.core[v]
        base,_,k = packet.core[representative]
        assert layer.setdefault(index,result.colors[v]) == result.colors[v]
        assert original == base and offset == g^k
    assert len(set(layer.values())) == 3 and len(result.names) == 771
    true_arms = {}
    for j,p in enumerate(packet.support):
        true_arms[p] = j,packet.flips[j]
        true_arms[p[::-1]] = j,1 ^ packet.flips[j]

    def original(e):
        a,b,h = e
        x,_,g = packet.core[a]
        y,_,k = packet.core[b]
        return *sorted((x,y)),h^g^k

    relation = {}
    for i,arms in enumerate(result.projected.banks):
        pair = tuple(frozenset(map(original,arm)) for arm in arms)
        relation[i] = true_arms[pair]
    counts = {}
    for row,qty in result.projected.counts.items():
        h = 0
        for literal in row:
            j,k = relation[abs(literal)-1]
            assert j < 3
            h |= (int(literal<0)^k)<<j
        counts[h] = qty
    assert counts == dict(zip((0,7),quantities,strict=True))
    read = result.projected
    for i in result.fresh:
        bank = tuple(map(frozenset,read.banks[i]))
        arms = result.laws[bank] if bank in result.laws else result.laws[bank[::-1]][::-1]
        assert all(signed_transition_entropy(arm,keep_relative_sign=False)==0 for arm in arms)
    other = Counter({row:5-qty for row,qty in read.counts.items()})
    old = majority_word(other.elements())
    rival = min(read.common,key=lambda label:(sum(label[j]!=old[j+1] for j in read.moving),label))
    assert rival != read.selected
    return rival


def constant_bank_calls(native):
    names = set(map(abs,native.ordinary[:,1:].ravel().tolist()))
    for value in (0,1):
        active = [(a,b) for p,a,b in native.raw.rows if (p<0) == value]
        candidate = named_two_sat(names,active)
        if candidate is not None:
            fixed = {s.pivot:value for s in native.raw.stars}
            word,cost = native.word(candidate,0,fixed_pivots=fixed)
            assert cost == 0
            return value+1,(word,cost)
    return 2,None


def compare(quantities, folder):
    packet = indexed_hole_chart(quantities)
    raw = packet.ordinary()
    signatures = []
    for decorated in (False,True):
        path = Path(folder)/'signed-native.i32'
        digest = write_native(path,raw,decorated)
        with path.open('rb') as stream:
            assert digest == file_digest(stream,'sha256').hexdigest()
        assert digest == DIGESTS[quantities][int(decorated)]
        result,chosen = numbered_three_index_word(path,alphabet=61)
        wrong = audit_source(packet,result,quantities)
        native,read = result.native,result.projected
        assert native.decorated == decorated and native.raw.rows == tuple(raw)
        try:
            read_three_index_chart(native,alphabet=62)
        except ValueError as err:
            assert '61-index' in str(err)
        else:
            raise AssertionError("the retained certificate used an unregistered extra index")
        selected = read.selected
        prices = []
        checked = 0
        for words in (chosen,
                      tuple(native.word(result.exterior(wrong),f,fixed_pivots=result.pivots(selected))
                            for f in (0,1)),
                      tuple(native.word(result.exterior(wrong),f,fixed_pivots=result.pivots(wrong))
                            for f in (0,1))):
            costs = []
            for word,cost in words:
                n,actual = rescore(path,word)
                assert actual == cost and n == len(packet.frames)*30*(25 if decorated else 19)
                costs.append(actual)
                checked += n
            prices.append(tuple(costs))
        expected_stale = 130 if quantities == (3,2) else 128
        assert prices == [(0,0),(expected_stale,expected_stale),(0,0)]
        calls,early = constant_bank_calls(native)
        assert calls == 2 and early is None
        changed = sum(result.exterior(selected)[v] != result.exterior(wrong)[v] for v in result.names)
        assert changed == 387 and result.lift_edges == 340 and len(result.observations) == 9744
        print('weights',quantities,'P',len(packet.frames),'signed stream',digest,'proper source atoms',
              packet.checked_atoms,'calibration edges',result.lift_edges,'rank cut',sorted(read.removed),
              'counts',dict(read.counts),'selected',selected,'changed indexed bits',changed,
              'fixed on',len(result.observations),'pivots; native selected / stale / recoordinated',prices,
              'constant binary calls',calls,'zero',early is not None,'literal evaluations',checked,flush=True)
        signatures.append((read.selected,read.removed,tuple(prices),changed,calls,early is not None))
        del result,native,chosen,early,words,word
    assert signatures[0] == signatures[1]
    return signatures[0]


if __name__ == '__main__':
    with TemporaryDirectory(prefix='signed-hole-layers-') as root:
        first = compare((3,2),root)
        second = compare((2,3),root)
    assert first[0] != second[0] and first[1] == second[1]
